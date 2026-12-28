import Filter403

namespace Digits403.Loss.Recovery
open Filter
variable {w x y z k : Bits} {l : List Bits} {q : Query} {ans : Answer}
variable {t : Node} {i j : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem none (h : Eval q (w ++ x) ans y) (e : outs 62 ans w = []) : False := by
  obtain ⟨_,m,_⟩ := cover 62 h
  rw [e] at m
  cases m

theorem one (h : Eval q (w ++ x) ans y) (e : outs 62 ans w = [z]) :
    ∃ r, y = z ++ r := by
  obtain ⟨_,m,r,rfl⟩ := cover 62 h
  rw [e] at m
  cases List.mem_singleton.mp m
  exact ⟨_,rfl⟩

theorem matchesLow (h : Eval q (w ++ x) ans y)
    (e : (outs 62 ans w).all (fun u => u.take z.length == z) = true) :
    ∃ r, y = z ++ r := by
  obtain ⟨v,m,r,rfl⟩ := cover 62 h
  have p := eq_of_beq (List.all_eq_true.mp e v m)
  have a := List.take_append_drop z.length v
  rw [p] at a
  exact ⟨v.drop z.length ++ r, by rw [← List.append_assoc, a]⟩



def second := bits "011001010010110111111001101001110111000010011110100001"
def qs := bits "011001010010110111111001101001110111000010011110110010100"
def g1 := bits "0110010100101101111110011010011101110000100111101100101100011"
def a1 := bits "0110010100101101111110011010011101110000100111101110111111001"
def j1 := bits "10111000011111010011100111110011001001111001001001001110011001"
def b1 := bits "10111000011111010011100111110011001001111001001001001110011100"
def g2 := bits "1011111000011100110111001110110110011001001001101100100100111"
def a2 := bits "11110111101000011101011110100100111100111101001110011001"
def j2 := bits "10100101100110011000011100101101000011101001110100"
def b2 := bits "10100101100110011000011100101101000011101001110101"
def g3 := bits "1010010110011001100001110010110110011001110100011"
theorem forceQ (h : Row (.pend (second ++ x)) i t j) :
    ∃ a, t = .base (L (R (I (qs ++ a)))) ∧ i = j+1 := by
  cases h with
  | p p =>
    obtain ⟨_,_,_,g,_⟩ := p
    exact (none g rfl).elim
  | q q =>
    obtain ⟨_,a,rfl⟩ := q
    obtain ⟨_,rfl⟩ := one (w:=I (P second)) (x:=x) (z:=qs) a rfl
    exact ⟨_,rfl,rfl⟩

theorem forceH1 (h : Row (.base (L (R (I (qs ++ x))))) i t j) :
    ∃ b, t = .base (I (b1 ++ b)) ∧ j = i := by
  let src := L (R (I qs))
  change Row (.base (src ++ x)) i t j at h
  cases h with
  | g g c =>
    obtain ⟨_,rfl⟩ := one (z:=g1) g rfl
    exact (none c rfl).elim
  | h g a b c =>
    obtain ⟨_,rfl⟩ := one (z:=g1) g rfl
    obtain ⟨r,rfl⟩ := one (z:=a1) a rfl
    obtain ⟨_,rfl⟩ := matchesLow (w:=J a1) (x:=r) (z:=j1) b rfl
    obtain ⟨_,rfl⟩ := one (z:=b1) c rfl
    exact ⟨_,rfl,rfl⟩
  | us g _ => exact (none (w:=I src) (x:=x) g rfl).elim
  | a e _ | bc e _ _ => exact (none (w:=I src) (x:=x) e rfl).elim

theorem forceH2 (h : Row (.base (I (b1 ++ x))) i t j) :
    ∃ b, t = .base (I (b2 ++ b)) ∧ j = i := by
  let src := I b1
  change Row (.base (src ++ x)) i t j at h
  cases h with
  | g g c =>
    obtain ⟨_,rfl⟩ := one (z:=g2) g rfl
    exact (none c rfl).elim
  | h g a b c =>
    obtain ⟨_,rfl⟩ := one (z:=g2) g rfl
    obtain ⟨r,rfl⟩ := matchesLow (z:=a2) a rfl
    obtain ⟨_,rfl⟩ := matchesLow (w:=J a2) (x:=r) (z:=j2) b rfl
    obtain ⟨_,rfl⟩ := one (z:=b2) c rfl
    exact ⟨_,rfl,rfl⟩
  | us g _ => exact (none (w:=I src) (x:=x) g rfl).elim
  | a e _ | bc e _ _ => exact (none (w:=I src) (x:=x) e rfl).elim

theorem forceG (h : Row (.base (I (b2 ++ x))) i t j) :
    ∃ b, t = .base (J (Z b)) ∧ j = i+1 := by
  change Row (.base ((I b2) ++ x)) i t j at h
  cases h with
  | g g c =>
    obtain ⟨_,rfl⟩ := one (z:=g3) g rfl
    obtain ⟨_,rfl⟩ := matchesLow (z:=W (Z [])) c rfl
    exact ⟨_,rfl,rfl⟩
  | h g a _ _ =>
    obtain ⟨_,rfl⟩ := one (z:=g3) g rfl
    exact (none a rfl).elim
  | us g _ => exact (none (w:=P b2) (x:=x) g rfl).elim
  | a e _ | bc e _ _ => exact (none (w:=P b2) (x:=x) e rfl).elim


#print axioms forceG


theorem two_gains {s r u v : Node} {m n o p : Nat}
    (a : Row (.pend (second ++ x)) (m+1) s i)
    (b : Row s i r j) (c : Row r j t n) (d : Row t n u o)
    (e : Row u o v p) :
    ∃ z, i = m ∧ j = m ∧ n = m ∧ o = m+1 ∧ v = .base z ∧ p = m+2 := by
  obtain ⟨_,rfl,h⟩ := forceQ a
  cases Nat.succ.inj h
  obtain ⟨_,rfl,rfl⟩ := forceH1 b
  obtain ⟨_,rfl,rfl⟩ := forceH2 c
  obtain ⟨_,rfl,rfl⟩ := forceG d
  obtain ⟨_,rfl,rfl⟩ := jz e
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms two_gains

end Digits403.Loss.Recovery
