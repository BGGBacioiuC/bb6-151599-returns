import Tape403
import Iterates403

/-!
Test [] n asks about the input word (0011)^n 1 in tape order.
Make 3*(2^n-1) applications of A. The output must end in 1(01)^n.
This is a sufficient condition for nonhalting on the actual machine.
-/

namespace Digits403
open TM H151599

theorem rounds {n x y} (i : Iter T n x y) :
    ∃ k, n ≤ k ∧ H151599.steps k (atEnd x) = some (atEnd y) := by
  induction i with
  | nil => exact ⟨0,Nat.le_refl _,rfl⟩
  | cons h j ih =>
    obtain ⟨u,a,rfl⟩ := h
    obtain ⟨m,hm⟩ := round_ok a
    obtain ⟨k,b,r⟩ := ih
    exact ⟨m+1+k, by omega, steps_seq trans hm r⟩

theorem stop_from_blank {n x y} (i : Iter T n [] x) (h : E x y) :
    HaltsFromBlank := by
  obtain ⟨k,_,r⟩ := rounds i
  obtain ⟨m,z,s,g⟩ := round_stop (.c1 h)
  exact ⟨9+k+m,z,steps_seq trans (steps_seq trans seed r) s,g⟩

theorem reach_of_test {n} (h : ∀ j, j ≤ n → Test [] j) :
    ∃ y k, Iter T n [] y ∧ n+9 ≤ k ∧ H151599.steps k init = some (atEnd y) := by
  have it : ∃ y, Iter T n [] y := by
    induction n with
    | zero => exact ⟨_,.nil _⟩
    | succ n ih =>
      obtain ⟨y,i⟩ := ih (fun j q => h j (Nat.le_succ_of_le q))
      obtain ⟨z,j⟩ := h (n+1) (Nat.le_refl _)
      exact ⟨_,i.snoc (extend i ((reads_iff _).mp j))⟩
  obtain ⟨y,i⟩ := it
  obtain ⟨k,b,r⟩ := rounds i
  exact ⟨y,9+k,i,by omega,steps_seq trans seed r⟩

/-- The outstanding hypothesis requires every n. -/
theorem sufficient (h : ∀ n, Test [] n) : ¬ HaltsFromBlank := by
  rintro ⟨n,c,r,s⟩
  obtain ⟨_,k,_,b,a⟩ := reach_of_test (n:=n) (fun j _ => h j)
  unfold H151599.steps at a
  rw [show k = n + ((k - n - 1) + 1) by omega, steps_halt trans r s] at a
  cases a

#print axioms reach_of_test
#print axioms stop_from_blank
#print axioms sufficient

end Digits403
