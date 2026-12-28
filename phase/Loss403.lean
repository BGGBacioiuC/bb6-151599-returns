import Digits403

/-!
Compressed arithmetic of bbchallenge 151599. Only finite answers are
used. The labels are defined in the accompanying README.
-/
namespace Digits403.Loss

abbrev R (x : Bits) := I (O x)
abbrev P (x : Bits) := I (I x)
abbrev Z (x : Bits) := O (O x)
abbrev W (x : Bits) := I (Z x)
abbrev L (x : Bits) := P (O x)
abbrev H (x : Bits) := P (Z x)
abbrev J (x : Bits) := P (W x)
def T (x y : Bits) := ∃ a, A (I x) a ∧ y = I a

/-- The neutral s move from phase B to phase P. -/
def Enter (x y : Bits) := ∃ b c, B x b ∧ C b c ∧ C (P c) y
/-- Each p move in phase P consumes one unit of reserve. -/
def Pay (x y : Bits) := ∃ g a f, G x g ∧ A g a ∧ A (J a) f ∧ y = W f

variable {x y z u v w : Bits}

theorem oddE (e : E x y) : ∃ t, y = I t := by
  cases e <;> exact ⟨_, rfl⟩

theorem oddC (c : C x y) : ∃ t, y = I t := by
  cases c with | c1 e => exact oddE e

theorem oddG (g : G x y) : ∃ t, y = I t := by
  cases g with
  | g1e e => exact oddE e
  | g1b _ _ => exact ⟨_, rfl⟩

theorem noBR (b : B (R x) y) : False := by
  cases b with | b1 g => cases g

theorem noEZ (e : E (Z x) y) : False := by
  cases e with | e0 c => cases c

theorem noCW (c : C (W x) y) : False := by
  cases c with | c1 e => exact noEZ e

theorem noEL (e : E (L x) y) : False := by
  cases e with | e1 b _ => exact noBR b

theorem noCJ (c : C (J x) y) : False := by
  cases c with | c1 e => cases e with | e1 b _ => exact noBR b

theorem eP (e : E (P x) y) : ∃ g t, G x g ∧ A g t ∧ y = W t := by
  cases e with
  | e1 b a =>
    cases b with
    | b1 g =>
      cases a with
      | a1b d => cases d with | b0 h => exact ⟨_,_,g,h,rfl⟩
      | a1g h => cases h

theorem gW (g : G (W x) y) : ∃ t, E x t ∧ y = P t := by
  cases g with
  | g1e e => exact (noEZ e).elim
  | g1b b c =>
    cases b with
    | b0 a =>
      cases a
      cases c with | c1 e => exact ⟨_,e,rfl⟩

theorem eW (e : E (W x) y) : T x y := by
  cases e with
  | e1 b a =>
    cases b with | b0 d => cases d; exact ⟨_,a,rfl⟩

theorem gIW (g : G (I (W x)) y) : T x y := by
  cases g with
  | g1e e => exact eW e
  | g1b b _ => exact (noBR b).elim

theorem aW (a : A (W x) y) : y = Z (I x) := by
  exact (a.unique (.a1b (.b0 (.a0 _)))).2

theorem cR (c : C (R x) y) : ∃ t, C x t ∧ y = P t := by
  cases c with
  | c1 e => cases e with | e0 d => exact ⟨_,d,rfl⟩

theorem aR (a : A (R x) y) : ∃ t, A x t ∧ y = Z t := by
  cases a with
  | a1b b => cases b with | b0 d => exact ⟨_,d,rfl⟩
  | a1g g => cases g

theorem cPI (c : C (P (I x)) y) : ∃ g a, G x g ∧ A g a ∧ y = W a := by
  cases c with | c1 e => exact eP e

theorem aJ (a : A (J x) y) :
    (∃ t, T x t ∧ y = W t) ∨ ∃ e, E x e ∧ y = Z (R (P e)) := by
  cases a with
  | a1b b =>
    cases b with
    | b1 g =>
      obtain ⟨_,e,rfl⟩ := gW g
      exact .inr ⟨_,e,rfl⟩
  | a1g g => exact .inl ⟨_,gIW g,rfl⟩

theorem tW (h : T (W x) y) : ∃ t, E x t ∧ y = H (P t) := by
  obtain ⟨_,a,rfl⟩ := h
  cases a with
  | a1b b => exact (noBR b).elim
  | a1g g =>
    obtain ⟨_,e,rfl⟩ := gW g
    exact ⟨_,e,rfl⟩

theorem tZ (h : T (Z x) y) : y = W (I x) := by
  obtain ⟨_,a,rfl⟩ := h
  rw [aW a]

theorem noGIHP (g : G (I (H (P x))) y) : False := by
  cases g with
  | g1e e => exact noEL e
  | g1b b c =>
    cases b with
    | b1 d =>
      obtain ⟨_,e,rfl⟩ := gW d
      obtain ⟨_,_,_,_,rfl⟩ := eP e
      obtain ⟨_,k,_⟩ := cR c
      exact noCJ k

theorem gJ (g : G (J x) y) : ∃ t, y = P t := by
  cases g with
  | g1e e => cases e with | e1 b _ => exact (noBR b).elim
  | g1b _ _ => exact ⟨_,rfl⟩

/-- The gate for a further loss fails on every J word. -/
theorem noGateJ (t : T (J x) y) (g : G (I y) z) (e : E z u) : False := by
  obtain ⟨_,a,rfl⟩ := t
  cases a with
  | a1g k =>
    obtain ⟨_,rfl⟩ := gJ k
    exact noGIHP g
  | a1b b =>
    cases b with
    | b1 _ =>
      obtain ⟨_,d,rfl⟩ := gIW g
      cases d with
      | a1b k => exact noBR k
      | a1g _ => exact noEL e

theorem payTwice (p : Pay x y) (g : G x (P z)) (k : G y w) :
    ∃ r s, G (I z) r ∧ E r s := by
  obtain ⟨_,_,_,d,a,f,rfl⟩ := p
  cases (g.unique d).2
  obtain ⟨_,e,_⟩ := gW k
  rcases aJ f with ⟨_,t,rfl⟩ | ⟨_,_,rfl⟩
  · have m := eW e
    cases a with
    | a1b b =>
      cases b with
      | b1 _ =>
        obtain rfl := tZ t
        obtain ⟨_,h,_⟩ := tW m
        exact (noEL h).elim
    | a1g h =>
      obtain ⟨_,v,_⟩ := tW t
      exact ⟨_,_,h,v⟩
  · exact (noEZ e).elim

theorem noPayJ (p : Pay (W (W (J x))) y) (g : G y z) : False := by
  have p' := p
  obtain ⟨_,_,_,d,_⟩ := p'
  obtain ⟨_,e,rfl⟩ := gW d
  obtain ⟨_,_,h,k⟩ := payTwice p d g
  exact noGateJ (eW e) h k

theorem gR (g : G (R x) y) : ∃ t, C x t ∧ y = P t ∨ (∃ q, A x q ∧ C q t ∧ y = P t) := by
  cases g with
  | g1e e => cases e with | e0 c => exact ⟨_,.inl ⟨c,rfl⟩⟩
  | g1b b c => cases b with | b0 a => exact ⟨_,.inr ⟨_,a,c,rfl⟩⟩

theorem tR (t : T (R x) y) : ∃ k, y = H (P k) := by
  obtain ⟨_,a,rfl⟩ := t
  cases a with
  | a1b b => exact (noBR b).elim
  | a1g g =>
    rcases gR g with ⟨_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ <;> exact ⟨_,rfl⟩

theorem aHP (a : A (H (P x)) y) (p : Pay (W y) z) (g : G z u) : False := by
  cases a with
  | a1b _ =>
    obtain ⟨_,_,_,d,_⟩ := p
    obtain ⟨_,e,_⟩ := gW d
    exact noEZ e
  | a1g d =>
    obtain ⟨_,e,rfl⟩ := gW d
    obtain ⟨_,_,_,_,rfl⟩ := eP e
    exact noPayJ p g

theorem aZ (t : T (Z x) y) (a : A y z) (p : Pay (W z) u) : False := by
  obtain rfl := tZ t
  obtain rfl := aW a
  obtain ⟨_,_,_,d,_⟩ := p
  obtain ⟨_,e,_⟩ := gW d
  exact noEZ e

/-- After s, the inner C value cannot have come from any P applied to
an odd word if the continuation contains two losses. -/
theorem noInnerP (c : C (P (I x)) y) (d : C (P (P y)) z) (p : Pay z u)
    (g : G u v) : False := by
  obtain ⟨_,_,k,a,rfl⟩ := cPI c
  obtain ⟨_,_,h,b,rfl⟩ := cPI d
  have t := gIW h
  obtain ⟨_,rfl⟩ := oddG k
  cases a with
  | a1b _ => exact aZ t b p
  | a1g _ =>
    obtain ⟨_,rfl⟩ := tR t
    exact aHP b p g

theorem noSPPL (s : Enter (L x) y) (p : Pay y z) (g : G z u) : False := by
  obtain ⟨_,_,b,c,d⟩ := s
  cases b with
  | b1 k =>
    obtain ⟨_,j,rfl⟩ := cR c
    rcases gR k with ⟨_,⟨m,rfl⟩ | ⟨_,_,m,rfl⟩⟩ <;>
      obtain ⟨_,rfl⟩ := oddC m <;> exact noInnerP j d p g

theorem noSPPR (s : Enter (R x) y) : False := by
  obtain ⟨_,_,b,_⟩ := s
  exact noBR b

#print axioms noSPPL
#print axioms noSPPR

def Shape (x : Bits) : Prop :=
  (∃ d, x = W d) ∨ (∃ d, x = L d) ∨ (∃ d, x = P (I d))

/-- The suffixes possible after a K conversion back to B. -/
theorem oa2 (a : A (I x) y) (b : A y z) :
    (∃ d, I z = W d) ∨ ∃ d, I z = L d := by
  cases a with
  | a1b _ => cases b; exact .inr ⟨_,rfl⟩
  | a1g _ => obtain rfl := aW b; exact .inl ⟨_,rfl⟩

/-- A coarse necessary suffix condition on A and B outputs. -/
def Output (x : Bits) := (∃ t, x = I t) ∨ (∃ t, x = Z t)

theorem aU (a : A x y) : Output y := by
  cases a with
  | a1b _ => exact .inr ⟨_,rfl⟩
  | _ => exact .inl ⟨_,rfl⟩

theorem bU (b : B x y) : Output y := by
  cases b with
  | b0 a => exact aU a
  | _ => exact .inl ⟨_,rfl⟩

theorem eShape (e : E x y) : Shape y := by
  cases e with
  | e0 c =>
    obtain ⟨_,rfl⟩ := oddC c
    exact .inr (.inr ⟨_,rfl⟩)
  | e1 b a =>
    rcases bU b with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · cases a with
      | a1b _ => exact .inl ⟨_,rfl⟩
      | a1g _ => exact .inr (.inl ⟨_,rfl⟩)
    · cases a; exact .inr (.inl ⟨_,rfl⟩)

theorem cShape (c : C x y) : Shape y := by
  cases c with | c1 e => exact eShape e

theorem innerT (t : T x y) (c : C y z) (d : C (P (P z)) u)
    (p : Pay u v) (g : G v w) : ∃ f h, G x f ∧ G f h ∧ z = H h := by
  obtain ⟨_,a,rfl⟩ := t
  cases a with
  | a1b _ => exact (noCW c).elim
  | a1g k =>
    cases c with
    | c1 e =>
      obtain ⟨_,b,rfl⟩ := eW e
      cases b with
      | a1g h => exact ⟨_,_,k,h,rfl⟩
      | a1b n =>
        obtain ⟨_,rfl⟩ := oddG k
        cases n with
        | b1 _ =>
          obtain ⟨_,_,h,j,rfl⟩ := cPI d
          obtain ⟨_,rfl⟩ := tR (gIW h)
          exact (aHP j p g).elim

theorem innerE (shape : Shape x) (e : E x y) (c : C y z)
    (d : C (P (P z)) u) (p : Pay u v) (g : G v w) :
    ∃ r f h, x = W r ∧ G r f ∧ G f h ∧ z = H h := by
  rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨_,_,k,j,rfl⟩ := innerT (eW e) c d p g
    exact ⟨_,_,_,rfl,k,j,rfl⟩
  · exact (noEL e).elim
  · obtain ⟨_,_,_,_,rfl⟩ := eP e
    exact (noCW c).elim

theorem sppP (shape : Shape x) (s : Enter (P x) y) (p : Pay y z) (g : G z u) :
    ∃ r f h, x = W r ∧ G r f ∧ G f h ∧ C (P (P (H h))) y := by
  obtain ⟨_,_,b,c,d⟩ := s
  cases b with
  | b1 k =>
    obtain ⟨_,j,rfl⟩ := cR c
    cases k with
    | g1b _ m =>
      obtain ⟨_,rfl⟩ := oddC m
      exact (noInnerP j d p g).elim
    | g1e e =>
      obtain ⟨_,_,_,rfl,h,i,rfl⟩ := innerE shape e j d p g
      exact ⟨_,_,_,rfl,h,i,d⟩

#print axioms sppP

theorem gShape (g : G x y) : Shape y := by
  cases g with
  | g1e e => exact eShape e
  | g1b _ c =>
    obtain ⟨_,rfl⟩ := oddC c
    exact .inr (.inr ⟨_,rfl⟩)

theorem noGRI (g : G x (R (I y))) : False := by
  rcases gShape g with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> cases h

theorem noBOI (b : B x (O (I y))) : False := by
  rcases bU b with ⟨_,h⟩ | ⟨_,h⟩ <;> cases h

theorem bZ (b : B x (Z y)) : ∃ t, B t y := by
  cases b with
  | b0 a => cases a with | a1b k => exact ⟨_,k⟩

theorem noCGJ (g : G x y) (c : C y (W (L (I z)))) : False := by
  cases c with
  | c1 e =>
    cases e with
    | e1 b a =>
      cases a with
      | a1b k =>
        cases k with
        | b0 d =>
          cases d with
          | a0 =>
            cases b with
            | b0 u =>
              cases u with
              | a1g h => exact noGRI h
              | a0 =>
                cases g with
                | g1b _ m => obtain ⟨_,h⟩ := oddC m; cases h
                | g1e m =>
                  cases m with
                  | e0 p => obtain ⟨_,h⟩ := oddC p; cases h
                  | e1 j f =>
                    cases f with
                    | a1g h => obtain ⟨_,k⟩ := oddG h; cases k
                    | a0 =>
                      obtain ⟨_,p⟩ := bZ j
                      obtain ⟨_,t⟩ := bZ p
                      exact noBOI t
            | b1 h => obtain ⟨_,k⟩ := oddG h; cases k

end Digits403.Loss
