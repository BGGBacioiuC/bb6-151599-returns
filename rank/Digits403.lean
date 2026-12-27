/-!
Binary arithmetic for bbchallenge 151599. Each bit stands for two tape
cells. The rightmost bit comes first in a list. A calculation is a finite
derivation. No assumption of termination enters this definition.
-/
namespace Digits403

abbrev Bits := List Bool
abbrev O (x : Bits) : Bits := false :: x
abbrev I (x : Bits) : Bits := true :: x

inductive Query where
  | read | ask
inductive Answer where
  | a | b | c | g | e

/-- Two queries. A read returns a or c. An ask returns b, g or e.
The input and output words are independent of any outside tape. -/
inductive Eval : Query → Bits → Answer → Bits → Prop where
  | aNil : Eval .read [] .a (I [])
  | bNil : Eval .ask [] .b (I [])
  | a0 (x) : Eval .read (O x) .a (I x)
  | a1b {x y} : Eval .ask x .b y → Eval .read (I x) .a (O (O y))
  | a1g {x y} : Eval .ask x .g y → Eval .read (I x) .a (I (O (O y)))
  | c1 {x y} : Eval .ask x .e y → Eval .read (I x) .c y
  | b0 {x y} : Eval .read x .a y → Eval .ask (O x) .b y
  | b1 {x y} : Eval .ask x .g y → Eval .ask (I x) .b (I (O y))
  | g1e {x y} : Eval .ask x .e y → Eval .ask (I x) .g y
  | g1b {x y z} : Eval .ask x .b y → Eval .read y .c z → Eval .ask (I x) .g (I (I z))
  | e0 {x y} : Eval .read x .c y → Eval .ask (O x) .e (I (I y))
  | e1 {x y z} : Eval .ask x .b y → Eval .read y .a z → Eval .ask (I x) .e (I z)

abbrev A (x y : Bits) := Eval .read x .a y
abbrev B (x y : Bits) := Eval .ask x .b y
abbrev C (x y : Bits) := Eval .read x .c y
abbrev G (x y : Bits) := Eval .ask x .g y
abbrev E (x y : Bits) := Eval .ask x .e y

theorem Eval.unique {q x r y} (h : Eval q x r y) :
    ∀ {s z}, Eval q x s z → r = s ∧ y = z := by
  induction h with
  | aNil =>
    intro _ _ e
    cases e
    exact ⟨rfl,rfl⟩
  | bNil =>
    intro _ _ e
    cases e
    exact ⟨rfl,rfl⟩
  | a0 =>
    intro _ _ e
    cases e
    exact ⟨rfl,rfl⟩
  | a1b _ ih =>
    intro _ _ e
    cases e with
    | a1b u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | a1g u =>
      cases (ih u).1
    | c1 u =>
      cases (ih u).1
  | a1g _ ih =>
    intro _ _ e
    cases e with
    | a1b u =>
      cases (ih u).1
    | a1g u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | c1 u =>
      cases (ih u).1
  | c1 _ ih =>
    intro _ _ e
    cases e with
    | a1b u =>
      cases (ih u).1
    | a1g u =>
      cases (ih u).1
    | c1 u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
  | b0 _ ih =>
    intro _ _ e
    cases e with
    | b0 u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | e0 u =>
      cases (ih u).1
  | e0 _ ih =>
    intro _ _ e
    cases e with
    | b0 u =>
      cases (ih u).1
    | e0 u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
  | b1 _ ih =>
    intro _ _ e
    cases e with
    | b1 u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | g1e u =>
      cases (ih u).1
    | g1b u v =>
      cases (ih u).1
    | e1 u v =>
      cases (ih u).1
  | g1e _ ih =>
    intro _ _ e
    cases e with
    | b1 u =>
      cases (ih u).1
    | g1e u =>
      obtain ⟨_,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩
    | g1b u v =>
      cases (ih u).1
    | e1 u v =>
      cases (ih u).1
  | g1b _ _ ih jh =>
    intro _ _ e
    cases e with
    | b1 u =>
      cases (ih u).1
    | g1e u =>
      cases (ih u).1
    | g1b u v =>
      obtain ⟨_,rfl⟩ := ih u
      obtain ⟨_,rfl⟩ := jh v
      exact ⟨rfl,rfl⟩
    | e1 u v =>
      obtain ⟨_,rfl⟩ := ih u
      cases (jh v).1
  | e1 _ _ ih jh =>
    intro _ _ e
    cases e with
    | b1 u =>
      cases (ih u).1
    | g1e u =>
      cases (ih u).1
    | g1b u v =>
      obtain ⟨_,rfl⟩ := ih u
      cases (jh v).1
    | e1 u v =>
      obtain ⟨_,rfl⟩ := ih u
      obtain ⟨_,rfl⟩ := jh v
      exact ⟨rfl,rfl⟩

#print axioms Eval.unique

end Digits403
