import SeedLow

namespace Digits403.Loss.Low
open H151599 Guard

variable {x y : Bits} {m i j : Nat} {s r : Node}

/-- At positive balance we may safely perform one more row. At zero
balance we first require a finite protected path to a positive balance. -/
inductive Protected : Node → Nat → Prop where
  | base {x : Bits} {i : Nat} : 0 < i → Protected (.base x) i
  | pend {x : Bits} {i : Nat} : 1 < i → Protected (.pend x) i
  | wait {s : Node} {i : Nat} : Guard.Safe s i → (∀ {t j}, Row s i t j →
      Protected t (min j (bound t))) → Protected s i

theorem sameT {a b : Bits} (p : T x a) (q : T x b) : a = b := by
  obtain ⟨_,u,rfl⟩ := p
  obtain ⟨_,v,rfl⟩ := q
  exact congrArg I (u.unique v).2

theorem beginB : Protected (.base base0) 0 := by
  refine .wait True.intro ?_
  intro t j z
  cases z with
  | g g _ | h g _ _ _ =>
    have f := fourth
    change E (I base0) _ at f
    cases f with
    | e1 b _ => cases (g.unique b).1
  | us g _ => cases (g.unique fourth).1
  | a => exact .base (by simp [bound])
  | bc e t c =>
    have h := (fourth.unique e).2
    cases (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
    cases sameT fifth t
    cases c with
    | a => exact .base (by simp [bound])
    | c u =>
      obtain ⟨_,a⟩ := sixth
      cases (a.unique u).1

theorem beginP : Protected (.pend p0) 1 := by
  refine .wait (Nat.zero_lt_succ _) ?_
  intro t j z
  cases z with
  | p p => cases (p.cF.unique (tF third)).1
  | q q =>
    cases sameT third q
    exact beginB

theorem start : Protected (.base seed403) 0 := by
  refine .wait True.intro ?_
  intro t j z
  cases z with
  | g g _ | h g _ _ _ =>
    have f := first
    cases f with
    | g1e e => cases (e.unique g).1
    | g1b b _ => cases (b.unique g).1
  | us g c =>
    cases (first.unique g).2
    cases c with
    | c c =>
      cases (secondStep.unique c).2
      exact beginP
    | a a _ => cases (secondStep.unique a).1
  | a e _ | bc e _ _ => cases (first.unique e).1

theorem mainReady (x : Bits) : Protected (.pend (Filter.start ++ x)) 1 := by
  refine .wait (Nat.zero_lt_succ _) ?_
  intro _ j q
  obtain ⟨_,rfl,e⟩ := Filter.forceQ q
  cases Nat.succ.inj e
  refine .wait True.intro ?_
  intro _ _ h
  obtain ⟨_,rfl,rfl⟩ := Filter.forceH h
  refine .wait True.intro ?_
  intro _ _ g
  obtain ⟨_,rfl,rfl⟩ := Filter.forceG g
  exact .base (by simp [bound])

theorem secondReady (x : Bits) : Protected (.pend (Recovery.second ++ x)) 1 := by
  refine .wait (Nat.zero_lt_succ _) ?_
  intro _ j q
  obtain ⟨_,rfl,e⟩ := Recovery.forceQ q
  cases Nat.succ.inj e
  refine .wait True.intro ?_
  intro _ _ h
  obtain ⟨_,rfl,rfl⟩ := Recovery.forceH1 h
  refine .wait True.intro ?_
  intro _ _ h
  obtain ⟨_,rfl,rfl⟩ := Recovery.forceH2 h
  refine .wait True.intro ?_
  intro _ _ g
  obtain ⟨_,rfl,rfl⟩ := Recovery.forceG g
  exact .base (by simp [bound])

#print axioms start
#print axioms secondReady

/-- Only required on the p row that takes the capped balance from one
to zero. A third ending would refute this sufficient condition. -/
def LowRule : Prop :=
  ∀ x y, Seen (.pend x) 2 → Pay x y →
   (∃ h, y = Filter.start ++ h) ∨ ∃ h, y = Recovery.second ++ h

theorem positiveBase (v : 0 < i) (h : Row (.base x) i r j) :
    Protected r (min j (bound r)) := by
  cases h with
  | us _ c | bc _ _ c =>
    cases c with
    | c => exact .pend (Nat.lt_min.mpr ⟨Nat.succ_lt_succ v,by simp [bound]⟩)
    | a => exact .base (Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,by simp [bound]⟩)
  | h => exact .base (Nat.lt_min.mpr ⟨v,by simp [bound]⟩)
  | _ => exact .base (Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,by simp [bound]⟩)

theorem positivePend (rule : LowRule) (v : 1 < i) (p : Seen (.pend x) i)
    (h : Row (.pend x) i r j) : Protected r (min j (bound r)) := by
  cases h with
  | q => exact .base (Nat.lt_min.mpr ⟨Nat.lt_of_succ_lt_succ v,by simp [bound]⟩)
  | p a =>
    cases j with
    | zero => exact (Nat.lt_irrefl _ v).elim
    | succ k =>
      cases k with
      | zero =>
        rcases rule _ _ p a with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact mainReady _
        · exact secondReady _
      | succ _ => exact .pend (Nat.lt_min.mpr ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),by simp [bound]⟩)

theorem covered (rule : LowRule) (h : Seen s i) : Protected s i := by
  induction h with
  | start => exact start
  | next p a ih =>
    cases ih with
    | base b => exact positiveBase b a
    | pend d => exact positivePend rule d p a
    | wait _ f => exact f a

/-- This is a sufficient criterion. No proof of LowRule is assumed
elsewhere, and this file leaves that premise explicit. -/
theorem nonhalt_of_low_rule (rule : LowRule) : ¬ HaltsFromBlank := by
  apply nonhalt_of_no_threat
  have invariant : ∀ {s i}, Seen s i → Guard.Safe s i := by
    intro s i a
    cases covered rule a with
    | base => exact True.intro
    | pend k => exact Nat.lt_trans (Nat.zero_lt_succ 0) k
    | wait k _ => exact k
  rintro ⟨u,v,b,d⟩
  exact Nat.lt_irrefl 0 (invariant (.next b (.p d)))

#print axioms nonhalt_of_low_rule

end Digits403.Loss.Low
