import Signed403

/-!
Repeatable suffix criterion for 151599. A period may grow both the number
of H blocks and the ignored higher prefix. The two large finite witnesses
are explicit hypotheses of numerical_target.
-/
namespace Digits403.Loop
open H151599 TM
open Signed (P V W tg tb te)

variable {x y z s u : Bits} {n i j : Nat}

/-- The tail parameter is arbitrary. No query may inspect that tail.
Block counts here omit the constant surplus carried through the piece. -/
inductive Piece : Nat → Bits → Nat → Bits → Nat → Prop where
  | nil (x : Bits) (i : Nat) : Piece 0 x i x i
  | gain {x y z : Bits} {n i j : Nat} (reply : ∀ t, G (x ++ t) (y ++ t))
      (rest : Piece n y (i+1) z j) : Piece (n+1) x i z j
  | keep {x y z : Bits} {n i j : Nat} (reply : ∀ t, B (x ++ t) (y ++ t))
      (rest : Piece n (W y) i z j) : Piece (n+1) x i z j
  | spend {x y z : Bits} {n i j : Nat} (reply : ∀ t, E (x ++ t) (y ++ t))
      (rest : Piece n (V (P y)) i z j) : Piece (n+1) x (i+1) z j

theorem replay (h : Piece n x i y j) (tail : Bits) (extra : Nat) :
    Iter T n (blocks (extra+i) (x ++ tail)) (blocks (extra+j) (y ++ tail)) := by
  induction h with
  | nil => exact .nil _
  | @gain x y z n i j g _ ih =>
    rw [Nat.add_succ extra,blocks_succ] at ih
    exact .cons (lift_blocks _ (tg (g tail))) ih
  | keep b _ ih => exact .cons (lift_blocks _ (tb (b tail))) ih
  | spend e _ ih =>
    rw [Nat.add_succ extra,blocks_succ]
    exact .cons (lift_blocks _ (te (e tail))) ih

theorem join (a : Iter T i x y) (b : Iter T j y z) : Iter T (j+i) x z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem pump (a : Piece n s i (s ++ u) (i+j)) (p : 0 < n)
    (tail : Bits) (extra k : Nat) :
    ∃ b z, k ≤ b ∧ Iter T b (blocks (extra+i) (s ++ tail)) z := by
  induction k generalizing tail extra with
  | zero => exact ⟨0,_,Nat.le_refl _,.nil _⟩
  | succ k ih =>
    have step := replay a tail extra
    rw [List.append_assoc, show extra+(i+j) = extra+j+i by omega] at step
    obtain ⟨b,z,le,rest⟩ := ih (u ++ tail) (extra+j)
    exact ⟨b+n,z,by omega,join step rest⟩

/-- Sufficient for the unmodified raw six-state machine. -/
theorem nonhalt {m extra : Nat}
    (initRun : Iter T m [] (blocks (extra+i) (s ++ x)))
    (segment : Piece n s i (s ++ u) (i+j)) (pos : 0 < n) :
    ¬ HaltsFromBlank := by
  rintro ⟨k,c,r,h⟩
  obtain ⟨b,z,le,t⟩ := pump segment pos x extra k
  obtain ⟨a,la,run⟩ := rounds (join initRun t)
  have ex := steps_seq trans seed run
  unfold H151599.steps at ex
  rw [show 9+a = k + ((9+a-k-1)+1) by omega, steps_halt trans r h] at ex
  cases ex

/-- It suffices to check a start from blank and one open segment,
beginning with three H blocks. The actual start has 2,940,419 more. -/
theorem numerical_target
    (start : Iter T 10090991 [] (blocks 2940422 (s ++ x)))
    (loop : Piece 13969659 s 3 (s ++ u) 4066559) :
    ¬ HaltsFromBlank :=
  nonhalt (extra:=2940419) (i:=3) (j:=4066556) (n:=13969659) start loop (by decide)

#print axioms numerical_target
end Digits403.Loop
