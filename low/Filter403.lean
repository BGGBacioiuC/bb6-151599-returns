import Guard403

namespace Digits403.Loss.Filter
open Guard

/-- All known suffixes are low bit first. Reaching the end of the known
suffix or the recursion budget permits any higher result. -/
def outs : Nat → Answer → Bits → List Bits
  | 0, _, _ => [[]]
  | _+1, _, [] => [[]]
  | _+1, .a, false::w => [I w]
  | n+1, .a, true::w => (outs n .b w).map Z ++ (outs n .g w).map W
  | n+1, .b, false::w => outs n .a w
  | n+1, .b, true::w => (outs n .g w).map R
  | _+1, .c, false::_ => []
  | n+1, .c, true::w => outs n .e w
  | n+1, .e, false::w => (outs n .c w).map P
  | n+1, .e, true::w => ((outs n .b w).flatMap (outs n .a)).map I
  | _+1, .g, false::_ => []
  | n+1, .g, true::w => outs n .e w ++ ((outs n .b w).flatMap (outs n .c)).map P

def Covers (l : List Bits) (y : Bits) : Prop := ∃ v ∈ l, ∃ t, y = v ++ t

theorem cover (n : Nat) {q : Query} {ans : Answer} {w k y : Bits}
    (h : Eval q (w ++ k) ans y) : Covers (outs n ans w) y := by
  induction n generalizing q ans w k y with
  | zero => exact ⟨[],List.mem_cons_self ..,y,rfl⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨[],List.mem_cons_self ..,y,rfl⟩
    | cons d w =>
      simp only [List.cons_append] at h
      cases h with
      | a0 => exact ⟨_,List.mem_cons_self ..,k,rfl⟩
      | a1b b =>
        obtain ⟨v,hv,t,rfl⟩ := ih b
        exact ⟨Z v,List.mem_append_left _ (List.mem_map_of_mem hv),t,rfl⟩
      | a1g g =>
        obtain ⟨v,hv,t,rfl⟩ := ih g
        exact ⟨W v,List.mem_append_right _ (List.mem_map_of_mem hv),t,rfl⟩
      | b0 a => exact ih a
      | b1 g =>
        obtain ⟨v,hv,t,rfl⟩ := ih g
        exact ⟨R v,List.mem_map_of_mem hv,t,rfl⟩
      | c1 e => exact ih e
      | e0 e =>
        obtain ⟨v,hv,t,rfl⟩ := ih e
        exact ⟨P v,List.mem_map_of_mem hv,t,rfl⟩
      | e1 b a =>
        obtain ⟨v,hv,t,rfl⟩ := ih b
        obtain ⟨u,hu,s,rfl⟩ := ih a
        exact ⟨I u,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,hv,hu⟩),s,rfl⟩
      | g1e e =>
        obtain ⟨v,hv,t,rfl⟩ := ih e
        exact ⟨v,List.mem_append_left _ hv,t,rfl⟩
      | g1b b c =>
        obtain ⟨v,hv,t,rfl⟩ := ih b
        obtain ⟨u,hu,s,rfl⟩ := ih c
        exact ⟨P u,List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_flatMap.mpr ⟨_,hv,hu⟩)),s,rfl⟩

#print axioms cover

variable {w x y z k : Bits} {l : List Bits} {q : Query} {ans : Answer}
variable {t : Node} {i j : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem none (h : Eval q (w ++ x) ans y) (e : outs 35 ans w = []) : False := by
  obtain ⟨_,m,_⟩ := cover 35 h
  rw [e] at m
  cases m

theorem one (h : Eval q (w ++ x) ans y) (e : outs 35 ans w = [z]) :
    ∃ r, y = z ++ r := by
  obtain ⟨_,m,r,rfl⟩ := cover 35 h
  rw [e] at m
  cases List.mem_singleton.mp m
  exact ⟨_,rfl⟩

theorem matchesLow (h : Eval q (w ++ x) ans y)
    (e : (outs 35 ans w).all (fun u => u.take z.length == z) = true) :
    ∃ r, y = z ++ r := by
  obtain ⟨v,m,r,rfl⟩ := cover 35 h
  have p := eq_of_beq (List.all_eq_true.mp e v m)
  have a := List.take_append_drop z.length v
  rw [p] at a
  exact ⟨v.drop z.length ++ r, by rw [← List.append_assoc, a]⟩

def bits (s : String) : Bits := (s.toList.map (· == '1')).reverse
def start := bits "00101001011001001001"
def qA := bits "00101101100111100110100"
def hG := bits "001011011001111001101100011"
def hA := bits "101111011000011110011111001"
def hJ := bits "10111101111100100100101001110100"
def hB := bits "10111101111100100100101001110101"
def gG := bits "1011110111110010011011110100011"

theorem forceQ (h : Row (.pend (start ++ x)) i t j) :
    ∃ a, t = .base (L (R (I (qA ++ a)))) ∧ i = j+1 := by
  cases h with
  | p p =>
    obtain ⟨_,_,_,g,_⟩ := p
    exact (none g rfl).elim
  | q q =>
    obtain ⟨_,a,rfl⟩ := q
    obtain ⟨_,rfl⟩ := one (w:=I (P start)) (x:=x) (z:=qA) a rfl
    exact ⟨_,rfl,rfl⟩

theorem forceH (h : Row (.base (L (R (I (qA ++ x))))) i t j) :
    ∃ b, t = .base (I (hB ++ b)) ∧ j = i := by
  let src := L (R (I qA))
  change Row (.base (src ++ x)) i t j at h
  cases h with
  | g g c =>
    obtain ⟨_,rfl⟩ := one (z:=hG) g rfl
    exact (none c rfl).elim
  | h g a b c =>
    obtain ⟨_,rfl⟩ := one (z:=hG) g rfl
    obtain ⟨r,rfl⟩ := one (z:=hA) a rfl
    obtain ⟨_,rfl⟩ := one (w:=J hA) (x:=r) (z:=hJ) b rfl
    obtain ⟨_,rfl⟩ := one (z:=hB) c rfl
    exact ⟨_,rfl,rfl⟩
  | us g _ => exact (none (w:=I src) (x:=x) g rfl).elim
  | a e _ | bc e _ _ => exact (none (w:=I src) (x:=x) e rfl).elim

theorem forceG (h : Row (.base (I (hB ++ x))) i t j) :
    ∃ b, t = .base (J (Z (Z (R (W (P (P b))))))) ∧ j = i+1 := by
  change Row (.base ((I hB) ++ x)) i t j at h
  cases h with
  | g g c =>
    obtain ⟨_,rfl⟩ := one (z:=gG) g rfl
    obtain ⟨_,rfl⟩ := matchesLow (z:=W (Z (Z (R (W (P (P []))))))) c rfl
    exact ⟨_,rfl,rfl⟩
  | h g a _ _ =>
    obtain ⟨_,rfl⟩ := one (z:=gG) g rfl
    exact (none a rfl).elim
  | us g _ => exact (none (w:=P hB) (x:=x) g rfl).elim
  | a e _ | bc e _ _ => exact (none (w:=P hB) (x:=x) e rfl).elim

#print axioms forceG
theorem jz (h : Row (.base (J (Z x))) i t j) :
    ∃ b, t = .base b ∧ j = i+1 := by
  have g : G (I (W (Z x))) (W (I x)) :=
    .g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))
  have b : B (J (Z x)) (R (W (I x))) := .b1 g
  have e : E (I (J (Z x))) (W (Z (P x))) :=
    .e1 b (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
  cases h with
  | g k _ | h k _ _ _ => cases (b.unique k).1
  | us k _ => cases (e.unique k).1
  | a k f =>
    have h := (e.unique k).2
    cases (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
    exact (noEZ f).elim
  | bc k d c =>
    have h := (e.unique k).2
    cases (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
    obtain rfl := tZ d
    cases c with
    | c u => exact (noCJ u).elim
    | a => exact ⟨_,rfl,rfl⟩

/-- At this 20-bit ending any four completed rows must be q,h,g,c.
The adjusted balances from initial balance m are m,m,m+1,m+2. -/
theorem two_gains {s r u : Node} {m n o : Nat}
    (a : Row (.pend (start ++ x)) (m+1) s i)
    (b : Row s i r j) (c : Row r j t n) (d : Row t n u o) :
    ∃ v, i = m ∧ j = m ∧ n = m+1 ∧ u = .base v ∧ o = m+2 := by
  obtain ⟨_,rfl,h⟩ := forceQ a
  cases Nat.succ.inj h
  obtain ⟨_,rfl,rfl⟩ := forceH b
  obtain ⟨_,rfl,rfl⟩ := forceG c
  obtain ⟨_,rfl,rfl⟩ := jz d
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

#print axioms jz
#print axioms two_gains

end Digits403.Loss.Filter
