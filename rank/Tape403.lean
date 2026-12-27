import Machine
import Digits403

/-!
A finite calculation in Digits403 gives a real run of bbchallenge 151599.
The left side ends with two implicit pairs of ones next to the blanks.
Positions on its right can be filled with any tape during a visit.
-/

namespace Digits403
open TM H151599

/-- Left cells behind the first one, in order away from the head. -/
def behind : Bits → Tape
  | [] => app [true,true,true] blank
  | b :: x => cons b (cons true (behind x))

abbrev left (x : Bits) : Tape := cons true (behind x)
abbrev incoming (q : St) (x : Bits) (R : Tape) : Config := ⟨behind x, cons true R, q⟩
abbrev outgoing (q : St) (x : Bits) (R : Tape) : Config := ⟨left x, R, q⟩
abbrev atEnd (x : Bits) := outgoing .E x blank
def Reach (u v : Config) : Prop := ∃ k, H151599.steps k u = some v

theorem Reach.seq {u v w} (a : Reach u v) (b : Reach v w) : Reach u w := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  exact ⟨m+n, steps_seq trans hm hn⟩

theorem lead {u w : Config} (k : Nat) (v : Config)
    (a : H151599.steps k u = some v) (b : Reach v w) : Reach u w :=
  Reach.seq ⟨k,a⟩ b

def Visit (q q' : St) (x y : Bits) : Prop :=
  ∀ R, Reach (incoming q x R) (outgoing q' y R)

abbrev DE := Visit .D .E
abbrev DB := Visit .D .B
abbrev BE := Visit .B .E
abbrev BB := Visit .B .B

abbrev z (R : Tape) := cons false (cons true R)
abbrev o (R : Tape) := cons true (cons true R)
abbrev t (R : Tape) := cons true (cons false R)
abbrev b (R : Tape) := cons false (cons false R)

theorem lowD (x) : DE (O x) (I x) := fun _ => ⟨3,rfl⟩
theorem lowB (x) : BB (O x) (I x) := fun _ => ⟨3,rfl⟩

/-- The two visits at the left end used by the base cases. -/
theorem firstD : DE [] (I []) := fun _ => ⟨17,rfl⟩
theorem firstB : BE (I []) (O (I [])) := fun _ => ⟨21,rfl⟩

variable {x y u v w : Bits}

/-- One upper visit. -/
theorem backB (a : DE x y) : BE (I x) (O y) := by
  intro R
  refine lead 2 (incoming .D x (t R)) rfl ?_
  exact (a _).seq ⟨2,rfl⟩

theorem backDE (a : DB x u) (d : DE u y) : DE (I x) (I y) := by
  intro R
  refine lead 2 (incoming .D x (o R)) rfl ?_
  refine (a _).seq (lead 1 (incoming .D u (z R)) rfl ?_)
  exact (d _).seq ⟨2,rfl⟩

theorem backBB (a : DB x u) (d : DE u y) : BB (I x) (I y) := by
  intro R
  refine lead 2 (incoming .D x (t R)) rfl ?_
  refine (a _).seq (lead 1 (incoming .D u (b R)) rfl ?_)
  exact (d _).seq ⟨2,rfl⟩

theorem back02 (a : DE x u) (d : BE u y) : DE (I x) (O y) := by
  intro R
  refine lead 2 (incoming .D x (o R)) rfl ?_
  refine (a _).seq (lead 3 (incoming .B u (t R)) rfl ?_)
  exact (d _).seq ⟨2,rfl⟩

theorem back030 (a : DE x u) (d : BB u v) (e : DE v y) : DB (I x) (I y) := by
  intro R
  refine lead 2 (incoming .D x (o R)) rfl ?_
  refine (a _).seq (lead 3 (incoming .B u (t R)) rfl ?_)
  refine (d _).seq (lead 1 (incoming .D v (b R)) rfl ?_)
  exact (e _).seq ⟨2,rfl⟩

theorem back0310 (a : DE x u) (d : BB u v) (e : DB v w) (f : DE w y) :
    DE (I x) (I y) := by
  intro R
  refine lead 2 (incoming .D x (o R)) rfl ?_
  refine (a _).seq (lead 3 (incoming .B u (t R)) rfl ?_)
  refine (d _).seq (lead 1 (incoming .D v (b R)) rfl ?_)
  refine (e _).seq (lead 3 (incoming .D w (z R)) rfl ?_)
  exact (f _).seq ⟨2,rfl⟩

/-- The extra low zeroes are part of the digits restored at return. -/
def pathB (x y : Bits) : Prop := ∃ u, DE x u ∧ BE u (O y)
def pathC (x y : Bits) : Prop := ∃ u, DB x u ∧ DE u (O (O y))
def pathG (x y : Bits) : Prop := pathC x y ∨ ∃ u v, DE x u ∧ BB u v ∧ pathC v y
def pathE (x y : Bits) : Prop := ∃ u v w, DE x u ∧ BB u v ∧ DE v w ∧ pathB w y

theorem pathB.zero (a : DE x y) : pathB (O x) y :=
  ⟨_, lowD x, backB a⟩

theorem pathB.read (p : pathB x y) : DE (I x) (O (O y)) := by
  obtain ⟨_,h,k⟩ := p
  exact back02 h k

theorem pathG.read (p : pathG x y) : DE (I x) (I (O (O y))) := by
  rcases p with ⟨_,h,k⟩ | ⟨_,_,a,d,_,e,f⟩
  · exact backDE h k
  · exact back0310 a d e f

theorem pathE.read (p : pathE x y) : pathC (I x) y := by
  obtain ⟨_,_,_,a,d,e,_,f,g⟩ := p
  exact ⟨_,back030 a d e,back02 f g⟩

theorem pathC.zero (p : pathC x y) : pathE (O x) (I (I y)) := by
  obtain ⟨_,h,k⟩ := p
  exact ⟨_,_,_,lowD x, backBB h k, (pathB.zero (lowD y)).read, pathB.zero (lowD (I y))⟩

def Meaning : Answer → Bits → Bits → Prop
  | .a => DE
  | .b => pathB
  | .c => pathC
  | .g => pathG
  | .e => pathE

theorem Eval.sound {q x r y} (h : Eval q x r y) : Meaning r x y := by
  induction h with
  | aNil => exact firstD
  | bNil => exact ⟨_,firstD,firstB⟩
  | a0 => exact lowD _
  | a1b _ ih => exact pathB.read ih
  | a1g _ ih => exact pathG.read ih
  | c1 _ ih => exact pathE.read ih
  | b0 _ ih => exact pathB.zero ih
  | b1 _ ih => exact ⟨_,pathG.read ih,backB (lowD _)⟩
  | g1e _ ih => exact Or.inl (pathE.read ih)
  | g1b _ _ ih jh =>
    exact Or.inr ⟨_,_,pathB.read ih,lowB _,(pathC.zero jh).read⟩
  | e0 _ ih => exact pathC.zero ih
  | e1 _ _ ih jh =>
    exact ⟨_,_,_,pathB.read ih,lowB _,(pathB.zero jh).read,pathB.zero (lowD _)⟩

/-- A successful read gives another round. -/
theorem round_ok (h : A (I x) y) :
    ∃ k, H151599.steps (k+1) (atEnd x) = some (atEnd (I y)) := by
  have a : DE (I x) y := h.sound
  obtain ⟨n,hn⟩ := a (z blank)
  have f : H151599.steps 5 (atEnd x) = some (incoming .D (I x) (z blank)) := rfl
  have g : H151599.steps 2 (outgoing .E y (z blank)) = some (atEnd (I y)) := rfl
  exact ⟨5+n+1,steps_seq trans (a:=5+n) (b:=2) (steps_seq trans f hn) g⟩

/-- The other answer to the same read really does reach C reading one. -/
theorem round_stop (h : C (I x) y) : TM.Halts trans (atEnd x) := by
  have p : pathC (I x) y := h.sound
  obtain ⟨u,a,_⟩ := p
  obtain ⟨n,hn⟩ := a (z blank)
  have f : H151599.steps 5 (atEnd x) = some (incoming .D (I x) (z blank)) := rfl
  have g : H151599.steps 1 (outgoing .B u (z blank)) =
      some ⟨cons true (left u), cons true blank, .C⟩ := rfl
  exact ⟨5+n+1,_,steps_seq trans (steps_seq trans f hn) g,rfl⟩

theorem seed : H151599.steps 9 init = some (atEnd []) := by
  change H151599.steps 9 init = some ⟨app [true,true,true,true] blank,blank,.E⟩
  rfl

#print axioms round_ok
#print axioms round_stop

end Digits403
