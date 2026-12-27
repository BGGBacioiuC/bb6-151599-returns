import Rank403

/-!
For 151599, one word determines the next word. An even word adds one
and an odd word spends one. Only finite derivations are used.
-/

namespace Digits403.Signed
open H151599

abbrev P (x : Bits) := I (I x)
abbrev U (x : Bits) := I (P x)
abbrev W (x : Bits) := I (O (O x))
abbrev V (x : Bits) := W (I (O x))
abbrev F (x : Bits) := P (H (P x))

variable {x y z : Bits} {n m : Nat}

theorem oddE (e : E x y) : ∃ t, y = I t := by
  cases e <;> exact ⟨_,rfl⟩

theorem oddG (g : G x y) : ∃ t, y = I t := by
  cases g with
  | g1b _ _ => exact ⟨_,rfl⟩
  | g1e h => exact oddE h

theorem oddB (h : B (I x) y) : ∃ t, y = I t := by
  cases h with | b1 _ => exact ⟨_,rfl⟩

theorem te (h : E x y) : T (H x) (V (P y)) :=
  ⟨_, .a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 h))), rfl⟩

theorem tg (h : G x y) : T x (H y) := ⟨_, .a1g h, rfl⟩
theorem tb (h : B x y) : T x (W y) := ⟨_, .a1b h, rfl⟩

theorem wg (h : E x y) : G (W x) (P y) :=
  .g1b (.b0 (.a0 _)) (.c1 h)

theorem we (h : T x y) : E (W x) y := by
  obtain ⟨_,a,rfl⟩ := h
  exact .e1 (.b0 (.a0 _)) a

theorem vg (a : A x y) (b : A y z) : G (V x) (U z) :=
  wg (.e1 (.b0 a) b)

theorem ve (h : C x y) : E (V x) (H (P y)) :=
  we (tg (.g1e (.e0 h)))

theorem t_single (a : T x y) (b : T x z) : y = z := by
  obtain ⟨_,h,rfl⟩ := a
  obtain ⟨_,g,rfl⟩ := b
  rw [(h.unique g).2]

theorem ex_te (h : T x y) (e : E x z) : False := by
  obtain ⟨_,a,_⟩ := h
  cases (a.unique (.c1 e)).1

def Bad (n : Nat) (x : Bits) : Prop := ∃ y z, Iter T n x y ∧ E y z

theorem Bad.succ (h : T x y) (b : Bad n y) : Bad (n+1) x := by
  obtain ⟨u,v,i,e⟩ := b
  exact ⟨_,_,.cons h i,e⟩

theorem Bad.drop (h : T x y) (b : Bad n x) :
    ∃ k, n = k+1 ∧ Bad k y := by
  obtain ⟨_,_,i,e⟩ := b
  cases i with
  | nil => exact False.elim (ex_te h e)
  | cons p q =>
    cases t_single h p
    exact ⟨_,rfl,_,_,q,e⟩

theorem Bad.reply (b : Bad n (blocks m x)) : (∃ z, E x z) ∨ ∃ z, T x z := by
  obtain ⟨_,_,i,e⟩ := b
  cases i with
  | nil =>
    cases m with
    | zero => exact .inl ⟨_,e⟩
    | succ => exact False.elim (no_e_block e)
  | cons p _ =>
    rcases peel_all m p with a | ⟨u,a,_⟩
    · exact .inl a
    · exact .inr ⟨_,a⟩

theorem Bad.query (b : Bad n (blocks m x)) : AskResult x := by
  rcases b.reply with h | ⟨_,_,a,_⟩
  · exact .inr (.inr h)
  cases a with
  | a1b h => exact .inl ⟨_,h⟩
  | a1g h => exact .inr (.inl ⟨_,h⟩)

theorem Bad.w (b : Bad n (blocks m (W x))) : (∃ z, E x z) ∨ ∃ z, T x z := by
  rcases b.query with ⟨_,r⟩ | ⟨_,g⟩ | ⟨_,e⟩
  · cases r with | b1 h => cases h
  · cases g with
    | g1e h => cases h with | e0 a => cases a
    | g1b p c =>
      cases p with | b0 a =>
        cases a
        cases c with | c1 h => exact .inl ⟨_,h⟩
  · cases e with | e1 p a =>
      cases p with | b0 r =>
        cases r
        exact .inr ⟨_,_,a,rfl⟩

theorem Bad.v {t} (b : Bad n (blocks m (V (I t)))) :
    (∃ z, C (I t) z) ∨ ∃ y z, A (I t) y ∧ A y z := by
  rcases b.w with ⟨_,e⟩ | ⟨_,_,a,_⟩
  · cases e with | e1 p u =>
      cases p with | b0 r => exact .inr ⟨_,_,r,u⟩
  cases a with
  | a1b b => cases b with | b1 g => cases g
  | a1g g =>
    cases g with
    | g1e e =>
      cases e with | e0 c => exact .inl ⟨_,c⟩
    | g1b b c =>
      cases b with | b0 a =>
        cases a with
        | a1b _ => cases c
        | a1g _ => cases c with | c1 e => cases e with | e0 p => cases p

/-- The two possible updates of an odd argument. -/
inductive Low : Bits → Bits → Prop where
  | c {x y : Bits} : C x y → Low x (F y)
  | a {x y z : Bits} : A x y → A y z → Low x (O (U z))

/-- The transition does not inspect the running balance. -/
inductive Step : Bits → Bits → Prop where
  | odd {x y : Bits} : Low (I x) y → Step (I x) y
  | e {x y : Bits} : E x y → Step (O x) (P y)
  | be {x y z : Bits} : B x y → E y z → Step (O x) (O (P z))
  | bt {x y z : Bits} : B x y → T y z → Step (O x) (P z)
  | gt {x y z : Bits} : G x y → T y z → Step (O x) (O z)
  | ge {x y z u : Bits} : G x y → E y z → Low (P z) u → Step (O x) u

theorem Low.unique (h : Low x y) (k : Low x z) : y = z := by
  cases h with
  | c a =>
    cases k with
    | c b => rw [(a.unique b).2]
    | a b _ => cases (a.unique b).1
  | a a c =>
    cases k with
    | c b => cases (a.unique b).1
    | a b d => cases (a.unique b).2; rw [(c.unique d).2]

theorem Step.unique (h : Step x y) (k : Step x z) : y = z := by
  cases h with
  | odd a => cases k with | odd b => exact a.unique b
  | e a =>
    cases k with
    | e b => rw [(a.unique b).2]
    | be b d => cases (a.unique b).1
    | bt b d => cases (a.unique b).1
    | gt b d => cases (a.unique b).1
    | ge b d j => cases (a.unique b).1
  | be a c =>
    cases k with
    | e b => cases (a.unique b).1
    | be b d => cases (a.unique b).2; rw [(c.unique d).2]
    | bt b d => cases (a.unique b).2; exact False.elim (ex_te d c)
    | gt b d => cases (a.unique b).1
    | ge b d j => cases (a.unique b).1
  | bt a c =>
    cases k with
    | e b => cases (a.unique b).1
    | be b d => cases (a.unique b).2; exact False.elim (ex_te c d)
    | bt b d => cases (a.unique b).2; rw [t_single c d]
    | gt b d => cases (a.unique b).1
    | ge b d j => cases (a.unique b).1
  | gt a c =>
    cases k with
    | e b => cases (a.unique b).1
    | be b d => cases (a.unique b).1
    | bt b d => cases (a.unique b).1
    | gt b d => cases (a.unique b).2; rw [t_single c d]
    | ge b d j => cases (a.unique b).2; exact False.elim (ex_te c d)
  | ge a c f =>
    cases k with
    | e b => cases (a.unique b).1
    | be b d => cases (a.unique b).1
    | bt b d => cases (a.unique b).1
    | gt b d => cases (a.unique b).2; exact False.elim (ex_te d c)
    | ge b d j => cases (a.unique b).2; cases (c.unique d).2; exact f.unique j

/-- Starting with m units, some finite path is about to spend a unit at zero. -/
inductive Exit : Bits → Nat → Prop where
  | stop (x : Bits) : Exit (I x) 0
  | even {x y : Bits} {m : Nat} : Step (O x) y → Exit y (m+1) → Exit (O x) m
  | odd {x y : Bits} {m : Nat} : Step (I x) y → Exit y m → Exit (I x) (m+1)

def Final : Bits → Nat → Nat → Prop
  | [], _, _ => False
  | false :: v, k, j => Bad j (blocks (k+1) v)
  | true :: _, 0, j => j = 0
  | true :: t, k+1, j => Bad j (blocks k (V (I t)))

theorem low_drop {t} (b : Bad n (blocks m (V (I t)))) :
    ∃ k y, Low (I t) y ∧ Final y m k ∧ (k < n ∨ (k = 0 ∧ m = 0)) := by
  rcases b.v with ⟨z,c⟩ | ⟨y,z,a,d⟩
  · have e := ve c
    cases m with
    | zero => exact ⟨0,_,.c c,rfl,.inr ⟨rfl,rfl⟩⟩
    | succ m =>
      rw [blocks_succ] at b
      obtain ⟨k,equ,g⟩ := b.drop (lift_blocks m (te e))
      exact ⟨k,_,.c c,g,.inl (by omega)⟩
  · obtain ⟨k,equ,g⟩ := b.drop (lift_blocks m (tg (vg a d)))
    rw [← blocks_succ] at g
    exact ⟨k,_,.a a d,g,.inl (by omega)⟩

theorem high_drop (b : Bad n (blocks (m+1) x)) :
    ∃ k y, Step (O x) y ∧ Final y (m+1) k ∧ k < n := by
  rcases b.query with ⟨v,p⟩ | ⟨v,g⟩ | ⟨y,e⟩
  · obtain ⟨i,hi,c⟩ := b.drop (lift_blocks (m+1) (tb p))
    rcases c.w with ⟨z,e⟩ | ⟨z,t⟩
    · obtain ⟨k,hk,h⟩ := c.drop (lift_blocks (m+1) (tg (wg e)))
      rw [← blocks_succ] at h
      exact ⟨k,_,.be p e,h,by omega⟩
    · rw [blocks_succ] at c
      obtain ⟨k,hk,h⟩ := c.drop (lift_blocks m (te (we t)))
      exact ⟨k,_,.bt p t,h,by omega⟩
  · obtain ⟨i,hi,c⟩ := b.drop (lift_blocks (m+1) (tg g))
    rw [← blocks_succ] at c
    rcases c.reply with ⟨w,e⟩ | ⟨w,t⟩
    · rw [blocks_succ] at c
      obtain ⟨j,hj,h⟩ := c.drop (lift_blocks (m+1) (te e))
      obtain ⟨k,y,q,f,hk⟩ := low_drop h
      exact ⟨k,y,.ge g e q,f,by omega⟩
    · obtain ⟨k,hk,h⟩ := c.drop (lift_blocks (m+2) t)
      exact ⟨k,_,.gt g t,h,by omega⟩
  · rw [blocks_succ] at b
    obtain ⟨k,hk,h⟩ := b.drop (lift_blocks m (te e))
    exact ⟨k,_,.e e,h,by omega⟩

theorem zero_exit {x : Bits} (h : Final x 0 0) : Exit x 0 := by
  match x with
  | [] => contradiction
  | true :: t => exact .stop t
  | false :: t =>
    obtain ⟨_,_,_,_,s⟩ := high_drop (x:=t) (m:=0) (n:=0) h
    exact False.elim (Nat.not_lt_zero _ s)

theorem exit_of_final {x : Bits} {m n : Nat} (h : Final x m n) : Exit x m := by
  induction n using Nat.strongRecOn generalizing x m with
  | ind n ih =>
    match x, m with
    | [], _ => contradiction
    | true :: t, 0 => exact .stop t
    | false :: t, a =>
      obtain ⟨k,y,s,f,hk⟩ := high_drop (x:=t) (m:=a) (n:=n) h
      exact .even s (ih k hk f)
    | true :: t, a+1 =>
      obtain ⟨k,y,s,f,hk⟩ := low_drop (t:=t) (m:=a) (n:=n) h
      apply Exit.odd (.odd s)
      rcases hk with hk | ⟨rfl,rfl⟩
      · exact ih k hk f
      · exact zero_exit f

def End (x : Bits) (m : Nat) := ∃ k, Final x m k

theorem End.even (h : End (O x) m) : Stops (blocks (m+1) x) := h

theorem End.odd (h : End (I x) (m+1)) : Stops (blocks m (V (I x))) := h

theorem back (t : T x y) (h : Stops y) : Stops x := by
  obtain ⟨k,b⟩ : ∃ k, Bad k y := h
  exact ⟨_,b.succ t⟩

theorem BackE (e : E x y) (r : End (P y) m) : Stops (blocks m x) := by
  cases m with
  | zero => exact ⟨0,_,_,.nil _,e⟩
  | succ m =>
    rw [blocks_succ]
    exact back (lift_blocks m (te e)) r.odd

theorem low_back {t} (s : Low (I t) x) (h : End x m) :
    End (I t) (m+1) := by
  show Stops (blocks m (V (I t)))
  cases s with
  | c c => exact BackE (ve c) h
  | a a d =>
    have u := h.even
    rw [blocks_succ] at u
    exact back (lift_blocks m (tg (vg a d))) u

theorem high_back (s : Step (O x) y) (h : End y (m+1)) : End (O x) m := by
  show Stops (blocks (m+1) x)
  cases s with
  | e e => exact BackE e h
  | be p e =>
    have u := h.even
    rw [blocks_succ] at u
    exact back (lift_blocks _ (tb p)) (back (lift_blocks _ (tg (wg e))) u)
  | bt p t => exact back (lift_blocks _ (tb p)) (BackE (we t) h)
  | gt g t =>
    have u := back (lift_blocks _ t) h.even
    rw [blocks_succ] at u
    exact back (lift_blocks _ (tg g)) u
  | ge g e a =>
    have u := BackE e (low_back a h)
    rw [blocks_succ] at u
    exact back (lift_blocks _ (tg g)) u

theorem Exit.end (h : Exit x m) : End x m := by
  induction h with
  | stop _ => exact ⟨0,rfl⟩
  | odd s _ h => cases s with | odd a => exact low_back a h
  | even s _ h => exact high_back s h

/-- Counts of even and odd arguments in a nonempty prefix.
The last argument is counted even when it has no successor. -/
inductive Counts : Bits → Nat → Nat → Prop where
  | oneEven (x : Bits) : Counts (O x) 1 0
  | oneOdd (x : Bits) : Counts (I x) 0 1
  | even {x y : Bits} {i j : Nat} :
      Step (O x) y → Counts y i j → Counts (O x) (i+1) j
  | odd {x y : Bits} {i j : Nat} :
      Step (I x) y → Counts y i j → Counts (I x) i (j+1)

theorem Exit.counts (h : Exit x m) :
    ∃ i j, Counts x i j ∧ i + m < j := by
  induction h with
  | stop _ => exact ⟨_,_,.oneOdd _,by omega⟩
  | even p _ ih =>
    obtain ⟨_,_,c,k⟩ := ih
    exact ⟨_,_,.even p c,by omega⟩
  | odd p _ ih =>
    obtain ⟨_,_,c,k⟩ := ih
    exact ⟨_,_,.odd p c,by omega⟩

theorem Counts.exit {i j} (h : Counts x i j) (b : i + m < j) : Exit x m := by
  induction h generalizing m with
  | oneEven => exact False.elim (Nat.not_lt_zero _ b)
  | oneOdd =>
    cases m with
    | zero => exact .stop _
    | succ k => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ b))
  | even s _ ih =>
    rw [Nat.succ_add] at b
    exact .even s (ih b)
  | odd s _ ih =>
    cases m with
    | zero => exact .stop _
    | succ k => exact .odd s (ih (Nat.lt_of_succ_lt_succ b))

abbrev first := W (I [])
abbrev half := P first
/-- In ordinary binary this is 1001110 (78). -/
abbrev start := O half

theorem first_round : T [] first := tb .bNil
theorem second_round : T first (H half) :=
  tg (wg (.e1 .bNil (.a1b .bNil)))

theorem halt_iff_exit : HaltsFromBlank ↔ Exit start 0 := by
  constructor
  · intro h
    obtain ⟨n,b⟩ : ∃ n, Bad n [] := witness h
    obtain ⟨j,_,r⟩ := b.drop first_round
    obtain ⟨k,_,s⟩ := r.drop second_round
    exact exit_of_final (n:=k) s
  · intro h
    have r := back first_round (back second_round h.end.even)
    obtain ⟨_,_,_,i,e⟩ := r
    exact stop_from_blank i e

theorem halt_iff : HaltsFromBlank ↔ ∃ i j, Counts start i j ∧ i < j := by
  rw [halt_iff_exit]
  exact ⟨fun h => h.counts, fun ⟨_,_,p,r⟩ => p.exit r⟩

theorem nonhalt_iff : ¬ HaltsFromBlank ↔ ∀ i j, Counts start i j → j ≤ i := by
  rw [halt_iff]
  constructor
  · exact fun h i j c => Nat.le_of_not_gt (fun b => h ⟨i,j,c,b⟩)
  · exact fun h ⟨i,j,c,b⟩ => Nat.not_lt_of_ge (h i j c) b

#print axioms Step.unique
#print axioms halt_iff
#print axioms nonhalt_iff


end Digits403.Signed
