import Machine

/-! A constructed start for bbchallenge 151599. No assertion of reachability from blank. -/
namespace Witness403
open H151599

abbrev Finite := TM.FCfg St

/-- Read low bits first. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, k => (k%2 == 1) :: bits n (k/2)

/-- In the binary literal, each bit b denotes the pair b1, left to right. -/
def region : List Bool :=
  bits 251 0b11100000010000000001010000000100011000011000001011100000001000011100101010000010001000000001111001100111100110101010101100101101101000101110111101100100011000011000110100000101010100101000000000001011011100101010100000111001111010001010111010111011001

def start (k : Nat) : Finite :=
  let pairs := (List.replicate k [true,true,false,false]).flatten ++ region
  ⟨pairs.flatMap (fun x => [true,x]), [], .E⟩

def row (nl l nr r : Nat) (s : St) : Finite :=
  ⟨bits nl l, bits nr r, s⟩

structure Runs (n : Nat) (c d : Finite) : Prop where
  finite : fsteps n c = some d
  run : H151599.steps n c.toCfg = some d.toCfg

theorem done (n : Nat) (c d : Finite) (h : fsteps n c = some d) : Runs n c d :=
  ⟨h,(TM.FCfg.steps_eq trans n c).trans (congrArg (Option.map TM.FCfg.toCfg) h)⟩

theorem chainFin {n m c d e} (a : fsteps n c = some d) (b : fsteps m d = some e) :
    fsteps (n+m) c = some e := by
  induction n generalizing c with
  | zero =>
    change some c = _ at a
    cases a
    rw [Nat.zero_add]
    exact b
  | succ n ih =>
    rw [show (n+1)+m = n+m+1 by omega]
    unfold fsteps at a ⊢
    rw [TM.fsteps] at a ⊢
    cases hh : TM.fstep trans c with
    | none => rw [hh] at a; contradiction
    | some f =>
      rw [hh] at a
      exact ih (c := f) a

theorem Runs.chain {n m c d e} (a : Runs n c d) (b : Runs m d e) :
    Runs (n + m) c e := ⟨chainFin a.finite b.finite, TM.steps_seq trans a.run b.run⟩

/-- One copy of the physical word 01011111, nearest cell first. -/
def block : List Bool := [true,true,true,true,true,false,true,false]

/-- E at the right frontier with exactly k terminal blocks, at cut n. -/
def edge (n k : Nat) (c : Finite) : Bool :=
  c.l.length == n && c.st == .E && c.r.isEmpty &&
  (List.replicate k block).flatten.isPrefixOf c.l &&
  !((List.replicate (k+1) block).flatten.isPrefixOf c.l)

theorem halts {n : Nat} {c d : Finite} (a : Runs n c d) (b : fstep d = none) :
    TM.Halts trans c.toCfg :=
  ⟨n,d.toCfg,a.run,(TM.FCfg.step_eq trans d).trans (congrArg (Option.map TM.FCfg.toCfg) b)⟩

def StopsAt (n : Nat) (c : Finite) : Prop :=
  ∃ d, Runs n c d ∧ fstep d = none

theorem StopsAt.halts {n c} (h : StopsAt n c) : TM.Halts trans c.toCfg := by
  obtain ⟨d,r,t⟩ := h
  exact Witness403.halts r t

#print axioms StopsAt.halts
end Witness403
