import Challenge403
import Progress403

/-!
The rank of a word is the number of consecutive successful reads before
a C answer. If this never happens, no natural number is its rank.
-/

namespace Digits403
open H151599

inductive Rank : Bits → Nat → Prop where
  | zero {x y} (last : C x y) : Rank x 0
  | succ {x y m} (next : A x y) (tail : Rank y m) : Rank x (m+1)

variable {m n : Nat} {x y z : Bits}

theorem Rank.unique (h : Rank x m) (k : Rank x n) : m = n := by
  induction h generalizing n with
  | zero a =>
    cases k with
    | zero => rfl
    | succ b => cases (a.unique b).1
  | succ a _ ih =>
    cases k with
    | zero b => cases (a.unique b).1
    | succ b i =>
      cases (a.unique b).2
      exact congrArg Nat.succ (ih i)

theorem Rank.drop (a : A x y) (k : Rank x m) : ∃ n, Rank y n ∧ m = n+1 := by
  cases k with
  | zero b => cases (a.unique b).1
  | succ b i =>
    cases (a.unique b).2
    exact ⟨_,i,rfl⟩

theorem Rank.lift (h : Rank x m) : Rank (I (O x)) (2*m) := by
  induction h with
  | zero a => exact .zero (.c1 (.e0 a))
  | succ a _ ih =>
    rw [Nat.mul_succ]
    exact .succ (.a1b (.b0 a)) (.succ (.a0 _) ih)

theorem Rank.strip (k : Rank (I (O x)) m) : ∃ n, Rank x n ∧ m = 2*n := by
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    cases k with
    | zero a =>
      cases a with
      | c1 h =>
        cases h with
        | e0 h' => exact ⟨_,.zero h',rfl⟩
    | succ a q =>
      obtain ⟨y,h,rfl⟩ := carry a
      obtain ⟨j,r,rfl⟩ := Rank.drop (.a0 _) q
      obtain ⟨n,k,hj⟩ := ih j (by omega) r
      exact ⟨_,.succ h k,by omega⟩

theorem Rank.grow (g : G x y) (h : Rank (I y) m) : Rank (I x) (2*m+3) := by
  have a := (Rank.succ (.a0 y) h).lift
  rw [Nat.mul_succ] at a
  exact .succ (.a1g g) a

theorem Rank.shrink (g : G x y) (h : Rank (I x) m) :
    ∃ k, Rank (I y) k ∧ m = 2*k+3 := by
  obtain ⟨a,p,ha⟩ := Rank.drop (.a1g g) h
  obtain ⟨b,q,hb⟩ := p.strip
  obtain ⟨c,r,hc⟩ := Rank.drop (.a0 _) q
  exact ⟨_,r,by omega⟩

theorem no_e_block (a : E (H x) y) : False := by
  cases a with
  | e1 b _ =>
    cases b with
    | b1 g => cases g

theorem b_block (a : B (H x) y) : ∃ z, E x z := by
  cases a with
  | b1 g =>
    cases g with
    | g1e h =>
      cases h with
      | e0 c => cases c
    | g1b b c =>
      cases b with
      | b0 a =>
        cases a
        cases c with
        | c1 e => exact ⟨_,e⟩

theorem peel (a : T (H x) y) : (∃ z, E x z) ∨ ∃ z, T x z ∧ y = H z := by
  obtain ⟨u,h,rfl⟩ := a
  cases h with
  | a1b b => exact .inl (b_block b)
  | a1g g => exact .inr ⟨_,gain_block.mp g,rfl⟩

theorem peel_all (n : Nat) (a : T (blocks n x) y) :
    (∃ z, E x z) ∨ ∃ z, T x z ∧ y = blocks n z := by
  induction n generalizing y with
  | zero => exact .inr ⟨_,a,rfl⟩
  | succ n ih =>
    rcases peel a with ⟨z,e⟩ | ⟨z,t,rfl⟩
    · cases n with
      | zero => exact .inl ⟨_,e⟩
      | succ => exact False.elim (no_e_block e)
    · rcases ih t with h | ⟨w,k,rfl⟩
      · exact .inl h
      · exact .inr ⟨_,k,rfl⟩

def Stops (x : Bits) : Prop := ∃ j y z, Iter T j x y ∧ E y z

theorem early (n : Nat) (p : Rank (I (blocks n x)) m) (le : m ≤ count n) : Stops x := by
  induction n generalizing m x with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero le
    subst m
    cases p with
    | zero c =>
      cases c with | c1 e => exact ⟨_,_,_,.nil _,e⟩
  | succ n ih =>
    have act : ∃ w, T (blocks (n+1) x) w := by
      cases p with
      | zero c =>
        cases c with | c1 e => exact False.elim (no_e_block e)
      | succ a _ => exact ⟨_,_,a,rfl⟩
    obtain ⟨w,t⟩ := act
    rcases peel_all (n+1) t with ⟨_,e⟩ | ⟨y,h,_⟩
    · exact ⟨_,_,_,.nil _,e⟩
    · have g := gain_block.mpr (lift_blocks n h)
      obtain ⟨k,q,hk⟩ := Rank.shrink g p
      rw [count] at le
      obtain ⟨j,y,z,i,e⟩ := ih q (by omega)
      exact ⟨_,_,_,.cons h i,e⟩

theorem hit (i : Iter T n x y) (e : E y z) : Rank (I (blocks n x)) (count n) := by
  induction i with
  | nil => exact .zero (.c1 e)
  | @cons n x y z h j ih =>
    have r := Rank.grow (gain_block.mpr (lift_blocks n h)) (ih e)
    rw [count, Nat.mul_succ]
    exact r

/-- An exact arithmetic condition. The leftmost two protective pairs
are implicit. The input in tape order is (0011)^n 1. -/
theorem halt_iff_rank :
    HaltsFromBlank ↔ ∃ n, Rank (I (blocks n [])) (count n) := by
  constructor
  · intro a
    obtain ⟨n,x,y,i,e⟩ := witness a
    exact ⟨n,hit i e⟩
  · rintro ⟨n,h⟩
    obtain ⟨_,_,_,i,e⟩ := early n h (Nat.le_refl _)
    exact stop_from_blank i e

/-- It is enough to lower-bound the finite ranks. Any earlier C
answer on one of these words also certifies a halt. -/
theorem nonhalt_iff_bound :
    ¬ HaltsFromBlank ↔
      ∀ n m, Rank (I (blocks n [])) m → 3 * 2^n < m+3 := by
  constructor
  · intro nh n m p
    have le : count n < m := by
      apply Nat.lt_of_not_ge
      intro q
      obtain ⟨_,_,_,i,e⟩ := early n p q
      exact nh (stop_from_blank i e)
    rw [← count_closed]
    exact Nat.add_lt_add_right le _
  · intro h bad
    obtain ⟨n,p⟩ := halt_iff_rank.mp bad
    have r := h _ _ p
    rw [count_closed] at r
    exact Nat.lt_irrefl _ r

#print axioms halt_iff_rank
#print axioms nonhalt_iff_bound

/-- Other rules used by the small rank evaluator. -/
theorem rank_low : Rank (O x) m ↔ ∃ k, Rank (I x) k ∧ m = k+1 := by
  constructor
  · exact Rank.drop (.a0 _)
  · rintro ⟨_,h,rfl⟩
    exact .succ (.a0 _) h

theorem rank_carry : Rank (I (O x)) m ↔ ∃ k, Rank x k ∧ m = 2*k := by
  constructor
  · exact Rank.strip
  · rintro ⟨_,h,rfl⟩
    exact h.lift

theorem rank_b (h : B x y) :
    Rank (I x) m ↔ ∃ k, Rank y k ∧ m = 2*k+2 := by
  constructor
  · intro j
    obtain ⟨k,p,rfl⟩ := Rank.drop (.a1b h) j
    obtain ⟨l,q,rfl⟩ := Rank.drop (.a0 _) p
    obtain ⟨j',u,rfl⟩ := q.strip
    exact ⟨_,u,rfl⟩
  · rintro ⟨_,p,rfl⟩
    exact .succ (.a1b h) (.succ (.a0 _) p.lift)

theorem rank_g (h : G x y) :
    Rank (I x) m ↔ ∃ k, Rank (I y) k ∧ m = 2*k+3 := by
  constructor
  · exact Rank.shrink h
  · rintro ⟨_,p,rfl⟩
    exact Rank.grow h p

theorem rank_e (h : E x y) : Rank (I x) m ↔ m = 0 := by
  constructor
  · intro p
    exact p.unique (.zero (.c1 h))
  · rintro rfl
    exact .zero (.c1 h)

theorem rank_first (m : Nat) : ¬ Rank (I []) m := by
  intro p
  obtain ⟨k,q,r⟩ := (rank_b .bNil).mp p
  have := p.unique q
  omega

/-- After j completed rounds a rank test with j artificial blocks
can be evaluated at the new word, scaling the rank plus three. -/
theorem rank_scale (i : Iter T n x y) :
    Rank (I (blocks n x)) m ↔ ∃ k, Rank (I y) k ∧ m + 3 = 2^n * (k + 3) := by
  induction i generalizing m with
  | nil =>
    simp [blocks]
  | @cons n x y z h j ih =>
    rw [blocks, rank_g (gain_block.mpr (lift_blocks n h))]
    simp only [ih, Nat.pow_succ', Nat.mul_assoc]
    constructor
    · rintro ⟨_,⟨k,p,q⟩,rfl⟩
      exact ⟨_,p,by omega⟩
    · rintro ⟨k,p,q⟩
      have low : 3 ≤ 2^n * (k+3) :=
        Nat.le_trans (by omega : 3 ≤ k+3) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      exact ⟨2^n * (k+3) - 3,⟨_,p,by omega⟩,by omega⟩

#print axioms rank_scale

end Digits403
