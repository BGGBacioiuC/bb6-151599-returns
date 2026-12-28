import Signed403
import Loss403

/-!
Two physical phases for bbchallenge 151599. The balance in a base state
is m. In a pending state it is m minus one. The only possible negative
balance is a pending state with m = 0.
-/
namespace Digits403.Loss
open H151599
open Signed (Bad F V tg tb te we wg vg ve)

inductive Node where
  | base (x : Bits)
  | pend (x : Bits)

/-- At the intermediate word V w, either retain the completed C answer
or finish one extra round and return to the base phase. -/
inductive Convert : Bits → Node → Prop where
  | c {x y} : C x y → Convert x (.pend y)
  | a {x y z} : A x y → A y z → Convert x (.base (I z))

/-- The arithmetic rows in the README. The two choices of each
conversion account for the paired labels in the table. -/
inductive Row : Node → Nat → Node → Nat → Prop where
  | p {x y m} : Pay x y → Row (.pend x) (m+1) (.pend y) m
  | q {x y m} : T (P x) y → Row (.pend x) (m+1) (.base (L (R y))) m
  | g {x y z m} : G x y → C y z → Row (.base x) m (.base (P z)) (m+1)
  | h {x y z a b m} : G x y → A y z → A (J z) a → A a b →
      Row (.base x) m (.base (I b)) m
  | us {x w s m} : G (I x) w → Convert w s → Row (.base x) m s (m+1)
  | a {x y z m} : E (I x) (W y) → E y z → Row (.base x) m (.base z) (m+2)
  | bc {x y z s m} : E (I x) (W y) → T y z → Convert (P z) s →
      Row (.base x) m s (m+1)

inductive Failure : Node → Nat → Prop where
  | stop (x) : Failure (.pend x) 0
  | step {s m t k} : Row s m t k → Failure t k → Failure s m

variable {x y z u v w : Bits} {m n i j : Nat} {s r : Node}

theorem cF (c : C (F x) y) : Pay x y := by
  obtain ⟨_,_,g,a,rfl⟩ := cPI c
  obtain ⟨_,e,rfl⟩ := gW g
  obtain ⟨_,_,k,d,rfl⟩ := eP e
  exact ⟨_,_,_,k,d,a,rfl⟩

theorem Pay.cF (p : Pay x y) : C (F x) y := by
  obtain ⟨_,_,_,g,a,b,rfl⟩ := p
  have e : E (P x) _ := .e1 (.b1 g) (.a1b (.b0 a))
  exact .c1 (.e1 (.b1 (wg e)) (.a1b (.b0 b)))

theorem aF (a : A (F x) y) : ∃ t, T (P x) t ∧ y = Z (R t) := by
  cases a with
  | a1b b =>
    cases b with
    | b1 g => exact ⟨_,gain_block.mp g,rfl⟩
  | a1g g => exact (noGIHP g).elim

theorem tF (t : T (P x) y) : A (F x) (Z (R y)) :=
  .a1b (.b1 (gain_block.mpr t))

/-- A completed calculation at P is enough to dispatch every B row. -/
inductive Choice (x : Bits) : Prop where
  | g {y z : Bits} : G x y → C y z → Choice x
  | h {y z : Bits} : G x y → A y z → Choice x
  | us {y : Bits} : G (I x) y → Choice x
  | ab {y : Bits} : E (I x) (W y) → Choice x

theorem choice (h : AskResult (P (I x))) : Choice (I x) := by
  rcases h with ⟨_,b⟩ | ⟨_,g⟩ | ⟨_,e⟩
  · cases b with | b1 k => exact .us k
  · cases g with
    | g1e d =>
      obtain ⟨_,_,_,_,rfl⟩ := eP d
      exact .ab d
    | g1b b c =>
      cases b with
      | b1 k =>
        obtain ⟨_,j,_⟩ := cR c
        exact .g k j
  · obtain ⟨_,_,k,a,_⟩ := eP e
    exact .h k a

theorem roundG (g : G x y) (c : C y z) :
    Digits403.T (H (P x)) (H (H (P (P z)))) :=
  commute (tg (.g1b (.b1 g) (.c1 (.e0 c))))

theorem roundH (g : G x y) (a : A y z) :
    Digits403.T (H (P x)) (V (J z)) :=
  te (.e1 (.b1 g) (.a1b (.b0 a)))

theorem roundUS (g : G (I x) w) :
    Digits403.T (H (P x)) (H (V w)) :=
  commute (tb (.b1 g))

theorem roundAB (e : E (I x) (W y)) :
    Digits403.T (H (P x)) (H (H (W y))) :=
  commute (tg (.g1e e))

/-- The extra count in the pending phase accounts for consuming one H.
No input tape is assumed for an arbitrary pending parameter. -/
def Finish : Node → Nat → Nat → Prop
  | .base x, m, n => Bad n (blocks m (H (P x)))
  | .pend _, 0, n => n = 0
  | .pend x, m+1, n => ∃ k, n = k+1 ∧ Bad k (blocks m (V (F x)))

theorem finishC (c : C w x) (h : Bad n (blocks m (V w))) :
    Finish (.pend x) m n := by
  cases m with
  | zero =>
    change Bad n (V w) at h
    obtain ⟨_,_,a,_⟩ := h
    cases a with
    | nil => rfl
    | cons t _ => exact (Signed.ex_te t (ve c)).elim
  | succ m =>
    rw [blocks_succ] at h
    exact h.drop (lift_blocks m (te (ve c)))

theorem finishA (a : A w x) (b : A x y) (h : Bad n (blocks m (V w))) :
    ∃ k, Finish (.base (I y)) m k ∧ k < n := by
  obtain ⟨k,e,u⟩ := h.drop (lift_blocks m (tg (vg a b)))
  exact ⟨_,u,by omega⟩

theorem convertV (h : Bad n (blocks m (V (I w)))) :
    ∃ s k, Convert (I w) s ∧ Finish s m k ∧ k ≤ n := by
  rcases h.v with ⟨_,c⟩ | ⟨_,_,a,b⟩
  · exact ⟨_,_,.c c,finishC c h,Nat.le_refl _⟩
  · obtain ⟨_,f,l⟩ := finishA a b h
    exact ⟨_,_,.a a b,f,Nat.le_of_lt l⟩

def Proper : Node → Prop
  | .base x => ∃ t, x = I t
  | .pend _ => True

theorem Convert.proper (c : Convert w s) : Proper s := by
  cases c with
  | c => exact True.intro
  | a => exact ⟨_,rfl⟩

theorem Row.proper (a : Row s m r i) : Proper r := by
  cases a with
  | a _ e => obtain ⟨_,rfl⟩ := oddE e; exact ⟨_,rfl⟩
  | us _ c | bc _ _ c => exact c.proper
  | p _ => exact True.intro
  | _ => exact ⟨_,rfl⟩

def Next (s : Node) (m n : Nat) :=
  ∃ r i k, Row s m r i ∧ Finish r i k ∧ k < n

theorem pendNext (h : Finish (.pend x) (m+1) n) : Next (.pend x) (m+1) n := by
  obtain ⟨k,rfl,b⟩ := h
  rcases b.v with ⟨_,c⟩ | ⟨_,_,a,d⟩
  · exact ⟨_,_,_,.p (cF c),finishC c b,Nat.lt_succ_self _⟩
  · obtain ⟨_,t,rfl⟩ := aF a
    cases d
    obtain ⟨_,f,l⟩ := finishA (tF t) (.a0 _) b
    exact ⟨_,_,_,.q t,f,by omega⟩

theorem baseNext (h : Finish (.base (I x)) m n) : Next (.base (I x)) m n := by
  change Bad n (blocks m (H (P (I x)))) at h
  have b : Bad n (blocks (m+1) (P (I x))) := by rw [blocks_succ]; exact h
  cases choice b.query with
  | g g c =>
    obtain ⟨_,e,t⟩ := h.drop (lift_blocks m (roundG g c))
    rw [← blocks_succ] at t
    exact ⟨_,_,_,.g g c,t,by omega⟩
  | h g a =>
    obtain ⟨_,e,t⟩ := h.drop (lift_blocks m (roundH g a))
    rcases t.v with ⟨_,c⟩ | ⟨_,_,d,k⟩
    · exact (noCJ c).elim
    obtain ⟨_,f,l⟩ := finishA d k t
    exact ⟨_,_,_,.h g a d k,f,by omega⟩
  | us g =>
    obtain ⟨_,rfl⟩ := oddG g
    obtain ⟨_,e,t⟩ := h.drop (lift_blocks m (roundUS g))
    rw [← blocks_succ] at t
    obtain ⟨_,_,c,f,l⟩ := convertV t
    exact ⟨_,_,_,.us g c,f,by omega⟩
  | ab a =>
    obtain ⟨_,e,t⟩ := h.drop (lift_blocks m (roundAB a))
    rw [← blocks_succ,← blocks_succ] at t
    rcases t.w with ⟨_,d⟩ | ⟨_,d⟩
    · obtain ⟨_,j,u⟩ := t.drop (lift_blocks (m+2) (tg (wg d)))
      exact ⟨_,_,_,.a a d,u,by omega⟩
    · rw [blocks_succ] at t
      obtain ⟨_,j,u⟩ := t.drop (lift_blocks (m+1) (te (we d)))
      obtain ⟨_,_,c,f,l⟩ := convertV u
      exact ⟨_,_,_,.bc a d c,f,by omega⟩

theorem failureOfFinish (h : Finish s m n) (p : Proper s) : Failure s m := by
  induction n using Nat.strongRecOn generalizing s m with
  | ind n ih =>
    suffices (∃ x, s = .pend x ∧ m = 0) ∨ Next s m n by
      rcases this with ⟨_,rfl,rfl⟩ | ⟨_,_,_,r,f,k⟩
      · exact .stop _
      · exact .step r (ih _ k f r.proper)
    cases s with
    | base x => obtain ⟨_,rfl⟩ := p; exact .inr (baseNext h)
    | pend x =>
      cases m with
      | zero => exact .inl ⟨_,rfl,rfl⟩
      | succ => exact .inr (pendNext h)

def End (s : Node) (m : Nat) := ∃ n, Finish s m n

theorem End.base (h : End (.base x) m) : Stops (blocks m (H (P x))) := h

theorem End.pend (h : End (.pend x) (m+1)) : Stops (blocks m (V (F x))) := by
  obtain ⟨_,_,_,b⟩ := h
  exact ⟨_,b⟩

theorem Convert.back (c : Convert w s) (h : End s m) : Stops (blocks m (V w)) := by
  cases c with
  | c k =>
    cases m with
    | zero => exact ⟨0,_,_,.nil _,ve k⟩
    | succ m =>
      rw [blocks_succ]
      exact Signed.back (lift_blocks m (te (ve k))) h.pend
  | a a b => exact Signed.back (lift_blocks m (tg (vg a b))) h.base

theorem Row.back (a : Row s m r i) (h : End r i) : End s m := by
  cases a with
  | @p x y m p =>
    obtain ⟨n,k⟩ := Convert.back (.c p.cF) h
    exact ⟨n+1,n,rfl,k⟩
  | @q x y m t =>
    obtain ⟨n,k⟩ := Convert.back (.a (tF t) (.a0 _)) h
    exact ⟨n+1,n,rfl,k⟩
  | @g x y z m g c =>
    have u := h.base
    rw [blocks_succ] at u
    exact Signed.back (lift_blocks m (roundG g c)) u
  | @h x y z a b m g d f k =>
    exact Signed.back (lift_blocks m (roundH g d)) (Convert.back (.a f k) h)
  | @us x w s m g c =>
    have u := c.back h
    rw [blocks_succ] at u
    exact Signed.back (lift_blocks m (roundUS g)) u
  | @a x y z m e f =>
    have u := Signed.back (lift_blocks (m+2) (tg (wg f))) h.base
    rw [blocks_succ,blocks_succ] at u
    exact Signed.back (lift_blocks m (roundAB e)) u
  | @bc x y z s m e t c =>
    have u := Signed.back (lift_blocks (m+1) (te (we t))) (c.back h)
    rw [blocks_succ] at u
    exact Signed.back (lift_blocks m (roundAB e)) u

theorem Failure.end (f : Failure s m) : End s m := by
  induction f with
  | stop => exact ⟨0,rfl⟩
  | step a _ ih => exact a.back ih

abbrev p5025 : Bits := [true,false,false,false,false,true,false,true,true,true,false,false,true]
abbrev p20169 : Bits := [true,false,false,true,false,false,true,true,false,true,true,true,false,false,true]
/-- The parameter 40345 in low-bit-first order. -/
abbrev seed403 : Bits := [true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,true]

theorem third : Digits403.T (H Signed.half) (V (P p5025)) := by
  have g : G Signed.first Signed.half := wg (.e1 .bNil (.a1b .bNil))
  exact te (.e1 (.b1 g) (.a1b (.b0 (.a1b (.b1 g)))))

theorem fourth : Digits403.T (V (P p5025)) (H (P seed403)) := by
  have a : A (P p5025) p20169 := .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))
  exact tg (vg a (.a1b (.b0 (.a0 _))))

theorem halt_iff : HaltsFromBlank ↔ Failure (.base seed403) 0 := by
  constructor
  · intro h
    obtain ⟨_,b⟩ : ∃ n, Bad n [] := witness h
    obtain ⟨_,_,k⟩ := b.drop Signed.first_round
    obtain ⟨_,_,t⟩ := k.drop Signed.second_round
    obtain ⟨_,_,s⟩ := t.drop third
    obtain ⟨n,_,e⟩ := s.drop fourth
    exact failureOfFinish (n := n) e ⟨_,rfl⟩
  · intro h
    have r := Signed.back Signed.first_round (Signed.back Signed.second_round
      (Signed.back third (Signed.back fourth h.end.base)))
    obtain ⟨_,_,_,a,b⟩ := r
    exact stop_from_blank a b

#print axioms halt_iff

/-- The arithmetic patterns are genuine rows. Conversely every pending
to pending move has the displayed Pay witness. -/
theorem Enter.row (e : Enter x y) (m : Nat) :
    Row (.base x) m (.pend y) (m+1) := by
  obtain ⟨_,_,b,c,d⟩ := e
  exact .us (.g1b b c) (.c d)

theorem pendingPay (r : Row (.pend x) m (.pend y) i) : Pay x y := by
  cases r with | p p => exact p

def DoubleLoss (x : Bits) : Prop := ∃ y z u, Enter x y ∧ Pay y z ∧ Pay z u

theorem noDoubleL (d : DoubleLoss (L x)) : False := by
  obtain ⟨_,_,_,s,p,_,_,_,g,_⟩ := d
  exact noSPPL s p g

theorem noDoubleW (d : DoubleLoss (W x)) : False := by
  obtain ⟨_,_,_,s,_⟩ := d
  exact noSPPR s

theorem noDoubleAA (a : A (I x) y) (b : A y z) (d : DoubleLoss (I z)) : False := by
  rcases oa2 a b with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e] at d; exact noDoubleW d
  · rw [e] at d; exact noDoubleL d

theorem noDoubleT (t : T x y) (d : DoubleLoss y) : False := by
  obtain ⟨_,a,rfl⟩ := t
  cases a with
  | a1b _ => exact noDoubleW d
  | a1g _ => exact noDoubleL d

theorem noDoubleA (e : E (P x) (W y)) (k : E y z) (d : DoubleLoss z) : False := by
  obtain ⟨_,_,g,a,h⟩ := eP e
  cases (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
  obtain ⟨_,rfl⟩ := oddG g
  cases a with
  | a1b _ => exact noEZ k
  | a1g _ => exact noDoubleT (eW k) d

/-- If an s entry can spend twice, the incoming row must be g.
It has earned one unit and its C answer is W applied to a word
admitting two consecutive G calculations. -/
theorem before_double (h : Row s m (.base x) i) (o : Proper s) (d : DoubleLoss x) :
    ∃ b t f j k, s = .base b ∧ i = m+1 ∧ G b t ∧ C t (W f) ∧
      x = J f ∧ G f j ∧ G j k := by
  cases h with
  | q _ => exact (noDoubleL d).elim
  | g g c =>
    obtain ⟨_,_,_,e,p,_,_,_,a,_⟩ := d
    obtain ⟨_,_,_,rfl,j,k,_⟩ := sppP (cShape c) e p a
    exact ⟨_,_,_,_,_,rfl,rfl,g,c,rfl,j,k⟩
  | h _ _ a b => exact (noDoubleAA a b d).elim
  | us g c =>
    obtain ⟨_,rfl⟩ := oddG g
    cases c with | a a b => exact (noDoubleAA a b d).elim
  | a e k =>
    obtain ⟨_,rfl⟩ := o
    exact (noDoubleA e k d).elim
  | bc _ _ c => cases c with | a a b => exact (noDoubleAA a b d).elim

inductive Reached : Node → Nat → Prop where
  | start : Reached (.base seed403) 0
  | step {s r : Node} {m i : Nat} : Reached s m → Row s m r i → Reached r i

theorem Reached.proper (h : Reached s m) : Proper s := by
  cases h with
  | start => exact ⟨_,rfl⟩
  | step _ a => exact a.proper

theorem double_requires_gain (h : Reached (.base x) i) (d : DoubleLoss x) :
    ∃ b m t f j k, Reached (.base b) m ∧ i = m+1 ∧ G b t ∧ C t (W f) ∧
      x = J f ∧ G f j ∧ G j k := by
  cases h with
  | start => exact (noDoubleW d).elim
  | step h r =>
    obtain ⟨_,_,_,_,_,rfl,e,g,c,l,u,v⟩ := before_double r h.proper d
    exact ⟨_,_,_,_,_,_,h,e,g,c,l,u,v⟩

#print axioms double_requires_gain

theorem no_double_at_zero (h : Reached (.base x) 0) : ¬ DoubleLoss x := by
  intro d
  obtain ⟨_,_,_,_,_,_,_,k,_⟩ := double_requires_gain h d
  cases k

theorem Failure.terminal (h : Failure s m) (p : Reached s m) :
    ∃ x, Reached (.pend x) 0 := by
  induction h with
  | stop => exact ⟨_,p⟩
  | step a _ ih => exact ih (.step p a)

theorem Reached.extend (p : Reached s m) (f : Failure s m) :
    Failure (.base seed403) 0 := by
  induction p with
  | start => exact f
  | step _ a ih => exact ih (.step a f)

theorem halt_iff_terminal : HaltsFromBlank ↔ ∃ x, Reached (.pend x) 0 := by
  rw [halt_iff]
  exact ⟨fun h => h.terminal .start,fun ⟨_,p⟩ => p.extend (.stop _)⟩

/-- This is the remaining universal obligation. -/
theorem nonhalt_iff_reserve :
    ¬ HaltsFromBlank ↔ ∀ x m, Reached (.pend x) m → 0 < m := by
  rw [halt_iff_terminal]
  constructor
  · intro h x m p
    cases m with
    | zero => exact (h ⟨_,p⟩).elim
    | succ => exact Nat.zero_lt_succ _
  · rintro h ⟨x,p⟩
    exact (Nat.lt_irrefl 0) (h x 0 p)

#print axioms no_double_at_zero
#print axioms halt_iff_terminal
#print axioms nonhalt_iff_reserve

theorem noAAJ (a : A (I x) y) (b : A y z) (e : I z = J w) : False := by
  rcases oa2 a b with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [e] at h <;> cases h

theorem noTJ (t : T x (J y)) : False := by
  obtain ⟨_,a,h⟩ := t
  cases a <;> cases h

theorem noAJ (e : E (P x) (W y)) (k : E y (J z)) : False := by
  obtain ⟨_,_,g,a,h⟩ := eP e
  cases (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
  obtain ⟨_,rfl⟩ := oddG g
  cases a with
  | a1b _ => exact noEZ k
  | a1g _ => exact noTJ (eW k)

theorem prevJ (a : Row s m (.base (J x)) i) (o : Proper s) :
    ∃ b t, s = .base b ∧ i = m+1 ∧ G b t ∧ C t (W x) := by
  cases a with
  | g g c => exact ⟨_,_,rfl,rfl,g,c⟩
  | h _ _ a b => exact (noAAJ a b rfl).elim
  | us g c =>
    obtain ⟨_,rfl⟩ := oddG g
    cases c with | a a b => exact (noAAJ a b rfl).elim
  | a e k =>
    obtain ⟨_,rfl⟩ := o
    exact (noAJ e k).elim
  | bc _ _ c => cases c with | a a b => exact (noAAJ a b rfl).elim

/-- All base words ending in 101100111 are unreachable for every balance.
The left prefix, including the empty prefix, is arbitrary. -/
theorem excluded_suffix (x : Bits) (m : Nat) :
    ¬ Reached (.base (J (L (I x)))) m := by
  intro h
  cases h with
  | step h r =>
    obtain ⟨_,_,_,_,g,c⟩ := prevJ r h.proper
    exact noCGJ g c

#print axioms excluded_suffix

end Digits403.Loss
