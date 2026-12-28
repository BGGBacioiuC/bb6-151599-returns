(* Standalone statement check for the BB6 contribution. No solver code here. *)
From BusyCoq Require Import Individual62 SuffixReturn.
From Coq Require Import String NArith.
Close Scope sym.
Open Scope string_scope.

Definition expected (p : state * sym) : option (sym * dir * state) :=
  match p with
  | (A,S0) => Some (S1,R,B) | (A,S1) => Some (S1,R,E)
  | (B,S0) => Some (S1,R,C) | (B,S1) => Some (S0,L,D)
  | (C,S0) => Some (S1,L,B) | (C,S1) => None
  | (D,S0) => Some (S1,R,A) | (D,S1) => Some (S1,L,D)
  | (E,S0) => Some (S1,R,A) | (E,S1) => Some (S0,R,F)
  | (F,S0) => Some (S1,R,E) | (F,S1) => Some (S0,L,C)
  end.

Example table_literal : TM_to_str M151599.tm =
  "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC".
Proof. reflexivity. Qed.

Example table_entries : forall q s, M151599.tm (q,s) = expected (q,s).
Proof. intros [] []; reflexivity. Qed.

Example intended_start : c0 = (A, (const S0, S0, const S0)).
Proof. reflexivity. Qed.

Theorem from_blank :
  ~ halts (TM_from_str "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC")
          (A, (const S0, S0, const S0)).
Proof. exact M151599.nonhalt. Qed.

(* Negative controls. Attempts to access the hole, use a missing
   block or run out of fuel all have to fail. *)
Import M151599.
Example missing_tail : advance 32 (Hi Hole) 3%N = Fail.
Proof. reflexivity. Qed.

Example empty_reserve : advance 32 (Hi Ground) 0%N = Fail.
Proof. reflexivity. Qed.

Example exhausted : advance 0 Ground 3%N = Fail.
Proof. reflexivity. Qed.

Example distinguish : equal (Lo Hole) (Lo Ground) = false.
Proof. reflexivity. Qed.

Check M151599.nonhalt.
Print Assumptions M151599.nonhalt.
Print Assumptions from_blank.
