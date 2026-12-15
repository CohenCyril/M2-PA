Require Import ZArith ssreflect ssrfun.

(* Monoid is
A Set M with a function M * M -> M, and an element neutral of M,
such that ( * ) is associative, and neutral is neutral on the left and the right
 *)

(* mixin *)
Record is_semigroup S := {
    add'' : S -> S -> S;
    addA : associative add'';
}.
(* Structure = Record *)
Structure SemiGroup := {
  SemiGroup_sort :> Set;
  SemiGroup_is_semigroup : is_semigroup SemiGroup_sort
}.

(* mixin *)
Record semigroup_is_monoid (M : Type) (s : is_semigroup M) := {
    zero : M;
    add''0l : left_id zero (add'' _ s);
    add''0r : right_id zero (add'' _ s);
}.

(* class *)
Record is_Monoid M := {
  Monoid_is_semigroup : is_semigroup M;
  Monoid_is_semigroup_is_monoid : semigroup_is_monoid _ Monoid_is_semigroup
}.

Structure Monoid := {
  Monoid_sort :> Set;
  Monoid_is_Monoid : is_Monoid Monoid_sort
}.

Record is_monoid (M : Type) := {
    zero' : M;
    add' : M -> M -> M;
    add'A : associative add';
    add'0l : left_id zero' add';
    add'0r : right_id zero' add';
}.
Definition is_monoid_to_is_Monoid M : is_monoid M -> is_Monoid M.
Admitted.

Check fun M : Monoid => M : Type.

Definition Z_is_monoid : is_monoid Z :=
  Build_is_monoid Z 0%Z Z.add Z.add_assoc Z.add_0_l Z.add_0_r.
Fail Canonical Z_Monoid : Monoid := Build_Monoid Z Z_is_monoid.

(* Set Typeclasses Debug. *)
Fail Check Z : Monoid.
Fail Definition add (m : Monoid) := add' _ (Monoid_is_monoid m).
Fail Check fun a b : Z => add _ a b.
