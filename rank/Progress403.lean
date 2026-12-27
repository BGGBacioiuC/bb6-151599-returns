import Tape403
import Iterates403

/-!
A query can take an unbounded time. To handle this possibility, prove that
it has an answer or that its pending visit supplies any specified finite
amount of execution. This argument never assumes that all visits finish.
-/

namespace Digits403
open TM H151599

def Safe (n : Nat) (u : Config) : Prop := ∃ v, H151599.steps n u = some v

variable {n : Nat} {u v : Config} {x y : Bits}

theorem Reach.before (h : Reach u v) (p : Safe n v) : Safe n u := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨w,hw⟩ := p
  have t := steps_seq trans hj hw
  rw [Nat.add_comm] at t
  exact steps_le trans t

theorem delay (k : Nat) (v : Config) (h : H151599.steps (k+1) u = some v)
    (p : Safe n v) : Safe (n+1) u := by
  obtain ⟨w,hw⟩ := p
  have t := steps_seq trans h hw
  rw [show k+1+n = (n+1)+k by omega] at t
  exact steps_le trans t

def Wait (n : Nat) (q : St) (x : Bits) : Prop :=
  ∀ R, Safe n (incoming q x R)

/-- An ask inspects up to three visits. Record which one is pending. -/
def Pending (n : Nat) (x : Bits) : Prop :=
  Wait n .D x ∨
    ∃ u, DE x u ∧ (Wait n .B u ∨ ∃ v, BB u v ∧ Wait n .D v)

theorem waitI (p : Pending n x) : Wait (n+1) .D (I x) := by
  intro R
  refine delay 1 (incoming .D x (o R)) rfl ?_
  rcases p with a | ⟨u,h,b | ⟨v,j,c⟩⟩
  · exact a _
  · apply (h _).before
    exact Reach.before (v:=incoming .B u (t R)) ⟨3,rfl⟩ (b _)
  · apply (h _).before
    apply Reach.before (v:=incoming .B u (t R)) ⟨3,rfl⟩
    apply (j _).before
    exact Reach.before (v:=incoming .D v (b R)) ⟨1,rfl⟩ (c _)

theorem waitB (p : Wait n .D x) : Wait (n+1) .B (I x) := by
  intro R
  exact delay 1 (incoming .D x (t R)) rfl (p _)

theorem waitIO (p : Wait n .D x) : Wait (n+1) .D (I (O x)) := by
  intro R
  exact delay 9 (incoming .D x (t (t R))) rfl (p _)

def ReadResult (x : Bits) := (∃ y, A x y) ∨ ∃ y, C x y
def AskResult (x : Bits) := (∃ y, B x y) ∨ (∃ y, G x y) ∨ ∃ y, E x y

theorem replies (n : Nat) :
    (∀ x, ReadResult x ∨ Wait n .D x) ∧ (∀ x, AskResult x ∨ Pending n x) := by
  induction n with
  | zero =>
    exact ⟨fun _ => .inr (fun _ => ⟨_,rfl⟩), fun _ => .inr (.inl (fun _ => ⟨_,rfl⟩))⟩
  | succ n ih =>
    constructor
    · intro x
      match x with
      | [] => exact .inl (.inl ⟨_,.aNil⟩)
      | false :: _ => exact .inl (.inl ⟨_,.a0 _⟩)
      | true :: x =>
        rcases ih.2 x with (⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩) | p
        · exact .inl (.inl ⟨_,.a1b a⟩)
        · exact .inl (.inl ⟨_,.a1g a⟩)
        · exact .inl (.inr ⟨_,.c1 a⟩)
        · exact .inr (waitI p)
    · intro x
      match x with
      | [] => exact .inl (.inl ⟨_,.bNil⟩)
      | false :: x =>
        rcases ih.1 x with (⟨_,a⟩ | ⟨_,a⟩) | p
        · exact .inl (.inl ⟨_,.b0 a⟩)
        · exact .inl (.inr (.inr ⟨_,.e0 a⟩))
        · exact .inr (.inr ⟨_,lowD x,.inl (waitB p)⟩)
      | true :: x =>
        rcases ih.2 x with (⟨y,a⟩ | ⟨_,a⟩ | ⟨_,a⟩) | p
        · rcases ih.1 y with (⟨_,j⟩ | ⟨_,j⟩) | p
          · exact .inl (.inr (.inr ⟨_,.e1 a j⟩))
          · exact .inl (.inr (.inl ⟨_,.g1b a j⟩))
          · exact .inr (.inr ⟨_,pathB.read a.sound,.inr ⟨_,lowB _,waitIO p⟩⟩)
        · exact .inl (.inl ⟨_,.b1 a⟩)
        · exact .inl (.inr (.inl ⟨_,.g1e a⟩))
        · exact .inr (.inl (waitI p))

theorem enough (x : Bits) (n : Nat) :
    (∃ j y z, Iter T j x y ∧ E y z) ∨ Safe n (atEnd x) := by
  induction n generalizing x with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    rcases (replies n).1 (I x) with (⟨u,a⟩ | ⟨u,c⟩) | p
    · rcases ih (I u) with ⟨j,y,z,i,h⟩ | p
      · exact .inl ⟨_,_,_,.cons ⟨_,a,rfl⟩ i,h⟩
      · obtain ⟨k,s⟩ := round_ok a
        exact .inr (delay k _ s p)
    · cases c with
      | c1 h => exact .inl ⟨_,_,_,.nil _,h⟩
    · exact .inr (delay 4 (incoming .D (I x) (z blank)) rfl (p _))

theorem witness (h : HaltsFromBlank) : ∃ n y z, Iter T n [] y ∧ E y z := by
  obtain ⟨n,u,r,s⟩ := h
  rcases enough [] (n+1) with a | p
  · exact a
  · obtain ⟨v,g⟩ := p
    have j := steps_seq trans seed g
    rw [show 9+(n+1) = n+(9+1) by omega, steps_halt trans r s] at j
    cases j

#print axioms witness

end Digits403
