import Digits403

/-!
Each test starts independently with n copies of the same four bits.
Only A is iterated in the test. The answer has to have a prescribed
suffix. We relate the tests for all n to successive rounds from blank.
-/

namespace Digits403

abbrev Relation := Bits → Bits → Prop

inductive Iter (f : Relation) : Nat → Relation where
  | nil (x) : Iter f 0 x x
  | cons {n x y z} (first : f x y) (rest : Iter f n y z) : Iter f (n+1) x z

variable {f : Relation} {n : Nat} {x y z u : Bits}

theorem Iter.snoc (i : Iter f n x y) (h : f y z) : Iter f (n+1) x z := by
  induction i with
  | nil => exact .cons h (.nil _)
  | cons a _ ih => exact .cons a (ih h)

theorem Iter.last (i : Iter f (n+1) x y) : ∃ t, Iter f n x t ∧ f t y := by
  induction n generalizing x with
  | zero =>
    cases i with
    | cons h j => cases j; exact ⟨_,.nil _,h⟩
  | succ n ih =>
    cases i with
    | cons h j =>
      obtain ⟨t,a,b⟩ := ih j
      exact ⟨_,.cons h a,b⟩

theorem Iter.unique (det : ∀ {s a b}, f s a → f s b → a = b)
    (i : Iter f n x y) (j : Iter f n x z) : y = z := by
  induction i with
  | nil => cases j; rfl
  | cons a _ ih =>
    cases j with
    | cons b c =>
      cases det a b
      exact ih c

/-- One complete round. Both the input and the output include every
copy of the block 0011. -/
def T (x y : Bits) : Prop := ∃ w, A (I x) w ∧ y = I w

abbrev H (x : Bits) := I (I (O (O x)))

def blocks : Nat → Bits → Bits
  | 0, x => x
  | n+1, x => H (blocks n x)

theorem gain_block : G (H x) y ↔ T x y := by
  constructor
  · intro h
    cases h with
    | g1e h =>
      cases h with
      | e1 b a =>
        cases b with
        | b0 q => cases q; exact ⟨_,a,rfl⟩
    | g1b b _ =>
      cases b with
      | b1 q => cases q
  · rintro ⟨_,a,rfl⟩
    exact .g1e (.e1 (.b0 (.a0 _)) a)

theorem commute (h : T x y) : T (H x) (H y) :=
  ⟨_,.a1g (gain_block.mpr h),rfl⟩

theorem lift_blocks (n : Nat) (h : T x y) : T (blocks n x) (blocks n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact commute ih

theorem lift_iter (i : Iter T n x y) : Iter T n (H x) (H y) := by
  induction i with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (commute a) ih

theorem blocks_succ (n : Nat) (x) : blocks (n+1) x = blocks n (H x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg H ih

theorem gain_iter (i : Iter T n x y) : Iter G n (blocks n x) y := by
  induction i with
  | nil => exact .nil _
  | @cons n x y z a _ ih =>
    exact .cons (gain_block.mpr (lift_blocks n a)) ih

/-- The extra test for n+1 extends an already known n-round run.
A later test alone need not imply the success of earlier ones. -/
theorem extend (i : Iter T n x y) (j : Iter G (n+1) (blocks (n+1) x) z) :
    T y z := by
  obtain ⟨w,a,b⟩ := j.last
  rw [blocks_succ] at a
  have e : w = H y := Iter.unique (fun h k => (h.unique k).2) a (gain_iter (lift_iter i))
  rw [e] at b
  exact gain_block.mp b

/-- With a low 01 the next two reads simulate one read above that pair. -/
theorem carry (h : A (I (O x)) y) : ∃ u, A x u ∧ y = O (O u) := by
  cases h with
  | a1b b => cases b; exact ⟨_,by assumption,rfl⟩
  | a1g g => cases g

theorem carry_even (n : Nat) :
    Iter A (2*n) (I (O x)) (I (O y)) ↔ Iter A n x y := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro i; cases i; exact .nil _
    · intro i; cases i; exact .nil _
  | succ n ih =>
    rw [Nat.mul_succ]
    constructor
    · intro i
      cases i with
      | cons h j =>
        obtain ⟨u,a,rfl⟩ := carry h
        cases j with
        | cons d k => cases d; exact .cons a (ih.mp k)
    · intro i
      cases i with
      | cons h j => exact .cons (.a1b (.b0 h)) (.cons (.a0 _) (ih.mpr j))

theorem even_end (n : Nat) (h : Iter A (2*n) (O (O x)) (I y)) : False := by
  induction n generalizing x with
  | zero => cases h
  | succ n ih =>
    rw [Nat.mul_succ] at h
    cases h with
    | cons a j =>
      cases a
      cases j with
      | cons b k =>
        obtain ⟨_,_,rfl⟩ := carry b
        exact ih k

theorem decode (n : Nat) :
    Iter A (2*(n+1)+1) (I x) (I (O y)) ↔ ∃ z, G x z ∧ Iter A n (I z) y := by
  constructor
  · intro i
    cases i with
    | cons h j =>
      cases h with
      | a1b => exact False.elim (even_end _ j)
      | a1g g =>
        have a := (carry_even _).mp j
        cases a with
        | cons b k => cases b; exact ⟨_,g,k⟩
  · rintro ⟨_,g,k⟩
    exact .cons (.a1g g) ((carry_even _).mpr (.cons (.a0 _) k))

/-- The count is 3 times (2^n - 1). -/
def count : Nat → Nat
  | 0 => 0
  | n+1 => 2 * (count n + 1) + 1

theorem count_closed (n : Nat) : count n + 3 = 3 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,Nat.pow_succ,← Nat.mul_assoc,← ih]; omega

/-- In tape order the returned word must end in 1(01)^n. -/
def mark : Nat → Bits → Bits
  | 0, x => I x
  | n+1, x => I (O (mark n x))

theorem reads_iff (n : Nat) : Iter A (count n) (I x) (mark n y) ↔ Iter G n x y := by
  induction n generalizing x with
  | zero =>
    change Iter A 0 (I x) (I y) ↔ Iter G 0 x y
    constructor <;> intro i <;> cases i <;> exact .nil _
  | succ n ih =>
    rw [count,mark,decode]
    constructor
    · rintro ⟨_,g,k⟩
      exact .cons g (ih.mp k)
    · intro i
      cases i with
      | cons g k => exact ⟨_,g,ih.mpr k⟩

def Test (x : Bits) (n : Nat) := ∃ y, Iter A (count n) (I (blocks n x)) (mark n y)

theorem all_tests (x : Bits) :
    (∀ n, Test x n) ↔ ∀ n, ∃ y, Iter T n x y := by
  constructor
  · intro h n
    induction n with
    | zero => exact ⟨_,.nil _⟩
    | succ n ih =>
      obtain ⟨y,i⟩ := ih
      obtain ⟨z,j⟩ := h (n+1)
      exact ⟨_,i.snoc (extend i ((reads_iff _).mp j))⟩
  · intro h n
    obtain ⟨y,i⟩ := h n
    exact ⟨_,(reads_iff _).mpr (gain_iter i)⟩

#print axioms all_tests

end Digits403
