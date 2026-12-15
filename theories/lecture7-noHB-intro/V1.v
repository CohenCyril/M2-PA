Require Import ZArith ssreflect ssrfun.

(* Monoid is
A Set M with a function M * M -> M, and an element neutral of M,
such that ( * ) is associative, and neutral is neutral on the left and the right
 *)

Record Monoid := {
    sort :> Set;
    zero : sort;
    add : sort -> sort -> sort;
    addA : associative add;
    add0l : left_id zero add;
    add0r : right_id zero add;
}.
About sort.
Set Printing All.
Print Graph.
Check fun M : Monoid => M : Type.
(* Definition Monoid' := { M : Set & {op : M -> M -> M & associative op}}. *)
(* Definition sort' (M : Monoid') : Set := projT1 M. *)
(* Definition addA' (M : Monoid') := projT2 (projT2 M). *)

(* Print sigT. *)
(* Print Monoid. *)

Canonical Z_Monoid : Monoid :=
  Build_Monoid Z 0%Z Z.add Z.add_assoc Z.add_0_l Z.add_0_r.

#[program]
Canonical prod_Monoid (m1 m2 : Monoid) : Monoid :=
  Build_Monoid (sort m1 * sort m2) (zero m1, zero m2) _ _ _ _.
Next Obligation. Admitted.
Next Obligation. Admitted.
Next Obligation. Admitted.
Next Obligation. Admitted.

Check fun a b : Z * Z => add _ a b.

Check Z : Monoid.
