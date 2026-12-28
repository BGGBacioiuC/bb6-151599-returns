import Phase403

namespace Digits403.Loss.Guard
open H151599

variable {x y z a b : Bits} {m n i j : Nat} {s r : Node}

/-- Keep at most three units of adjusted balance, including the one
unit owed by a pending state. No later gain can store a fourth unit. -/
def bound : Node → Nat
 | .base _ => 3
 | .pend _ => 4

inductive Seen : Node → Nat → Prop where
 | start : Seen (.base seed403) 0
 | next {s r : Node} {i j : Nat} : Seen s i → Row s i r j →
    Seen r (min j (bound r))

def Safe : Node → Nat → Prop
 | .base _, _ => True
 | .pend _, i => 0 < i

theorem bounded (h : Seen s i) : i ≤ bound s := by
  cases h with
  | start => exact Nat.zero_le _
  | next => exact Nat.min_le_right _ _

theorem mirror (h : Row s m r n) (le : i ≤ m) (p : Safe s i) :
    ∃ j, Row s i r j ∧ j ≤ n := by
  cases h with
  | p a =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ p).elim
    | succ k => exact ⟨_,.p a,Nat.le_of_succ_le_succ le⟩
  | q t =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ p).elim
    | succ k => exact ⟨_,.q t,Nat.le_of_succ_le_succ le⟩
  | g g c => exact ⟨_,.g g c,Nat.succ_le_succ le⟩
  | h g a b c => exact ⟨_,.h g a b c,le⟩
  | us g c => exact ⟨_,.us g c,Nat.succ_le_succ le⟩
  | a e f => exact ⟨_,.a e f,Nat.succ_le_succ (Nat.succ_le_succ le)⟩
  | bc e t c => exact ⟨_,.bc e t c,Nat.succ_le_succ le⟩

/-- Only p can cross the lower boundary. -/
def Threat : Prop := ∃ x y, Seen (.pend x) 1 ∧ Pay x y

theorem safe (no : ¬ Threat) (seen : Seen s i) : Safe s i := by
  cases seen with
  | start => exact True.intro
  | @next s r k j earlier step =>
    cases step with
    | p p =>
      cases j with
      | zero => exact (no ⟨_,_,earlier,p⟩).elim
      | succ m => exact Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
    | us _ c | bc _ _ c =>
      cases c with
      | a => exact True.intro
      | c => exact Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
    | _ => exact True.intro

theorem shadow (no : ¬ Threat) (h : Reached s m) : ∃ i, Seen s i ∧ i ≤ m := by
  induction h with
  | start => exact ⟨0,.start,Nat.le_refl 0⟩
  | step _ a ih =>
    obtain ⟨_,h,l⟩ := ih
    obtain ⟨_,r,j⟩ := mirror a l (safe no h)
    exact ⟨_,.next h r,Nat.le_trans (Nat.min_le_left _ _) j⟩

/-- Sufficient target. If this succeeds the raw machine cannot halt.
The reverse implication need not hold because the monitor discards gains. -/
theorem nonhalt_of_no_threat (no : ¬ Threat) : ¬ HaltsFromBlank := by
  apply nonhalt_iff_reserve.mpr
  intro x m p
  obtain ⟨i,h,l⟩ := shadow no p
  exact Nat.lt_of_lt_of_le (safe no h) l

#print axioms nonhalt_of_no_threat

/-- Neutral entry u. -/
def U (x : Bits) : Prop := ∃ w v, E x w ∧ C w v

/-- Neutral B to B row h. -/
def HRow (x y : Bits) : Prop :=
  ∃ g z a b, G x g ∧ A g z ∧ A (J z) a ∧ A a b ∧ y = I b

theorem uW (u : U (W x)) : ∃ t, G x t := by
  obtain ⟨_,_,e,c⟩ := u
  obtain ⟨_,a,rfl⟩ := eW e
  cases a with
  | a1b _ => exact (noCW c).elim
  | a1g g => exact ⟨_,g⟩

/-- The neutral h before a u is forced to use the even A result.
This identifies the entire destination, whatever the higher bits. -/
theorem hu (h : HRow x y) (u : U y) :
    ∃ r f, G x (I r) ∧ B r f ∧ y = W (H (I f)) := by
  obtain ⟨_,_,_,_,g,a,j,k,rfl⟩ := h
  rcases aJ j with ⟨_,t,rfl⟩ | ⟨_,_,rfl⟩
  · obtain rfl := aW k
    obtain ⟨_,d⟩ := uW u
    obtain ⟨_,rfl⟩ := oddG g
    cases a with
    | a1b m =>
      obtain rfl := tZ t
      exact ⟨_,_,g,m,rfl⟩
    | a1g _ =>
      obtain ⟨_,_,rfl⟩ := tW t
      exact (noGIHP d).elim
  · cases k
    obtain ⟨_,_,e,_⟩ := u
    exact (noEL e).elim

theorem gainLR (g : G (L (R x)) y) : ∃ t, y = L t := by
  cases g with
  | g1b b _ => exact (noBR b).elim
  | g1e e =>
    cases e with
    | e1 b a =>
      cases b with
      | b0 k =>
        obtain ⟨_,_,rfl⟩ := aR k
        cases a
        exact ⟨_,rfl⟩

/-- After q the base word is L (R x). Neither immediate u nor h,u
can follow q. This also covers a preceding p at any reserve. -/
theorem after_q (x : Bits) :
    ¬ U (L (R x)) ∧ ∀ y, HRow (L (R x)) y → ¬ U y := by
  constructor
  · rintro ⟨_,_,e,_⟩
    exact noEL e
  · intro y h u
    obtain ⟨_,_,g,b,_⟩ := hu h u
    obtain ⟨_,k⟩ := gainLR g
    cases k
    exact noBR b

#print axioms after_q

end Digits403.Loss.Guard
