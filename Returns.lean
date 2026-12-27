import Machine

/-! A return computation for the six-state machine with bbchallenge id 151599.
    The stack is written with the element to be used next first. -/
namespace Returns403

open TM H151599

inductive Op where
  | j | b | u
  deriving DecidableEq, Repr

inductive Dig where
  | c | e | d
  deriving DecidableEq, Repr

inductive Frame where
  | j | b | c
  deriving DecidableEq, Repr

abbrev Word := List Dig
abbrev Stack := List Frame

structure Job where
  op : Op
  todo : Stack
  input : Word
  deriving DecidableEq, Repr

/-- Dispatch to the next pending operation. An empty stack starts another B. -/
def pop : Stack → Word → Job
  | [], w => ⟨.b, [], w⟩
  | .j :: p, w => ⟨.j, p, w⟩
  | .b :: p, w => ⟨.b, p, w⟩
  | .c :: p, w => pop p (.c :: w)

def go : Job → Option Job
  | ⟨.j, p, .c :: w⟩ => some (pop p (.e :: w))
  | ⟨.j, p, .e :: w⟩ => some ⟨.b, .c :: p, w⟩
  | ⟨.j, p, .d :: w⟩ => some ⟨.u, .c :: .c :: p, w⟩
  | ⟨.j, p, []⟩ => some (pop p [.c, .c, .c])
  | ⟨.b, p, .c :: w⟩ => some (pop p (.d :: w))
  | ⟨.b, p, .e :: w⟩ => some ⟨.b, .j :: .j :: p, w⟩
  | ⟨.b, p, .d :: w⟩ => some ⟨.u, .b :: .c :: p, w⟩
  | ⟨.b, p, []⟩ => some (pop p [.c, .d])
  | ⟨.u, p, .c :: w⟩ => some ⟨.j, .j :: .j :: p, w⟩
  | ⟨.u, p, .e :: w⟩ => some ⟨.u, .c :: .c :: p, w⟩
  | ⟨.u, p, .d :: w⟩ => some ⟨.j, .j :: .j :: .c :: .c :: p, w⟩
  | ⟨.u, _, []⟩ => none

def seed : Job := ⟨.b, [], []⟩

inductive Fails : Job → Prop
  | stop {s} (h : go s = none) : Fails s
  | step {s t} (h : go s = some t) (f : Fails t) : Fails s

def tape : Word → Tape
  | [] => app [false, true] blank
  | .c :: w => app [true, true] (tape w)
  | .e :: w => app [true, false, true, false] (tape w)
  | .d :: w => app [true, false, true, false, false, false] (tape w)

def enter (L : Tape) (w : Word) : Op → Config
  | .j => ⟨app [true, true, true] L, tape w, .E⟩
  | .b => ⟨app [true, false, true, false, true] L, tape w, .E⟩
  | .u => ⟨app [true, true, true, false, true, false, true] L, tape w, .B⟩

def ret (L : Tape) (triple : Bool) (w : Word) : Config :=
  ⟨tail L, cons (L 0) (cons true (if triple then cons true (cons true (tape w)) else tape w)), .D⟩

def extra : Op → Bool
  | .u => true
  | _ => false

def base : Tape := app [true,true,true,true,true] blank
def pair (L : Tape) : Tape := app [true,true] L
def slot (L : Tape) : Tape := app [false,true] L

/-- The left half of the raw tape realizes the pending stack. The flag says
    whether the active operation returns three ones or a single one. -/
inductive Left : Tape → Bool → Stack → Prop
  | start : Left base false []
  | take {L p} (h : Left L false p) : Left L true (.c :: p)
  | give {L p} (h : Left L true p) : Left (pair L) false p
  | j {L p} (h : Left L false p) : Left (slot L) false (.j :: p)
  | b {L p} (h : Left L false p) : Left (slot (slot L)) true (.b :: .c :: p)

def Real (s : Job) (z : Config) : Prop :=
  ∃ L, Left L (extra s.op) s.todo ∧ z = enter L s.input s.op

theorem dispatch {L t p} (h : Left L t p) (w : Word) :
    ∃ n z, H151599.steps n (ret L t w) = some z ∧ Real (pop p w) z := by
  induction h generalizing w with
  | start => exact ⟨44, enter base w .b, rfl, base, .start, rfl⟩
  | take h ih => exact ih (.c :: w)
  | @give L p h ih =>
      obtain ⟨n,z,hz,r⟩ := ih w
      exact ⟨2+n, z, TM.steps_seq trans (a := 2) (c' := ret L true w) rfl hz, r⟩
  | @j L p h ih => exact ⟨2, enter L w .j, rfl, L, h, rfl⟩
  | @b L p h ih => exact ⟨14, enter (pair L) w .b, rfl, pair L, .give (.take h), rfl⟩

theorem emit {k L t p w z} (hs : H151599.steps (k+1) z = some (ret L t w))
    (h : Left L t p) :
    ∃ n z', H151599.steps (n+1) z = some z' ∧ Real (pop p w) z' := by
  obtain ⟨n,z',hz,r⟩ := dispatch h w
  exact ⟨k+n,z', TM.steps_congr trans (show (k+1)+n = k+n+1 by omega)
    (TM.steps_seq trans hs hz), r⟩

def Progress (z : Config) : Option Job → Prop
  | none => TM.Halts trans z
  | some t => ∃ n z', H151599.steps (n+1) z = some z' ∧ Real t z'

theorem advance {s z} (r : Real s z) : Progress z (go s) := by
  obtain ⟨q,p,w⟩ := s
  obtain ⟨L,h,rfl⟩ := r
  cases q with
  | j =>
    change Left L false p at h
    cases w with
    | nil => exact emit (k:=13) (w:=[.c,.c,.c]) (z:=enter L [] .j) rfl h
    | cons digit w =>
      cases digit with
      | c => exact emit (k:=5) (w:=.e :: w) (z:=enter L (.c::w) .j) rfl h
      | e => exact ⟨3, enter (pair L) w .b, rfl, pair L, .give (.take h), rfl⟩
      | d => exact ⟨5, enter (pair L) w .u, rfl, pair L, .take (.give (.take h)), rfl⟩
  | b =>
    change Left L false p at h
    cases w with
    | nil => exact emit (k:=45) (w:=[.c,.d]) (z:=enter L [] .b) rfl h
    | cons digit w =>
      cases digit with
      | c => exact emit (k:=17) (w:=.d :: w) (z:=enter L (.c::w) .b) rfl h
      | e => exact ⟨3, enter (slot (slot L)) w .b, rfl, slot (slot L), .j (.j h), rfl⟩
      | d => exact ⟨5, enter (slot (slot L)) w .u, rfl, slot (slot L), .b h, rfl⟩
  | u =>
    change Left L true p at h
    cases w with
    | nil =>
      exact ⟨1, ⟨app [true,true,true,true,false,true,false,true] L, cons true blank, .C⟩,
        rfl, rfl⟩
    | cons digit w =>
      cases digit with
      | c =>
        exact ⟨19, enter (slot (slot (pair L))) w .j, rfl, slot (slot (pair L)),
          .j (.j (.give h)), rfl⟩
      | e =>
        exact ⟨39, enter (pair (pair L)) w .u, rfl, pair (pair L),
          .take (.give (.take (.give h))), rfl⟩
      | d =>
        exact ⟨61, enter (slot (slot (pair (pair (pair L))))) w .j, rfl,
          slot (slot (pair (pair (pair L)))),
          .j (.j (.give (.take (.give (.take (.give h)))))), rfl⟩

theorem prepend {n z t} (run : H151599.steps n z = some t) (h : TM.Halts trans t) :
    TM.Halts trans z := by
  obtain ⟨m,y,r,f⟩ := h
  exact ⟨n+m,y, TM.steps_seq trans run r, f⟩

theorem fails_halts {s} (f : Fails s) {z} (r : Real s z) : TM.Halts trans z := by
  induction f generalizing z with
  | stop h =>
    have a := advance r
    rw [h] at a
    exact a
  | step h _ ih =>
    have a := advance r
    rw [h] at a
    obtain ⟨n,y,run,v⟩ := a
    exact prepend run (ih v)

theorem cover {s z} (r : Real s z) (n : Nat) :
    Fails s ∨ ∃ m y, n ≤ m ∧ H151599.steps m z = some y := by
  induction n generalizing s z with
  | zero => exact .inr ⟨0,z,Nat.le_refl _,rfl⟩
  | succ n ih =>
    have a := advance r
    cases h : go s with
    | none => exact .inl (.stop h)
    | some t =>
      rw [h] at a
      obtain ⟨k,y,run,v⟩ := a
      rcases ih v with f | ⟨m,u,b,e⟩
      · exact .inl (.step h f)
      · exact .inr ⟨k+1+m,u,by omega,TM.steps_seq trans run e⟩

theorem boot : H151599.steps 59 init = some (enter base [] .b) := rfl
theorem ready : Real seed (enter base [] .b) := ⟨base, .start, rfl⟩

/-- This identifies the open condition. It does not decide the right side. -/
theorem halt_iff : HaltsFromBlank ↔ Fails seed := by
  constructor
  · rintro ⟨n,c,a,b⟩
    rcases cover ready (n+1) with f | ⟨m,z,h,e⟩
    · exact f
    have r := TM.steps_seq trans boot e
    rw [show 59 + m = n + ((59 + m - n - 1) + 1) by omega, TM.steps_halt trans a b] at r
    cases r
  · exact fun f => prepend boot (fails_halts f ready)

#print axioms halt_iff
end Returns403
