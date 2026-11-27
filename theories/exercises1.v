From mathcomp Require Import boot zify ring algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.

(**************)
(* Exercise 1 *)
(**************)

Lemma sum_odd n : \sum_(i < n) (2 * i + 1) = n ^ 2.
Proof.
Admitted.

(**************)
(* Exercise 2 *)
(**************)

Lemma sum_exp x n : x ^ n.+1 - 1 = (x - 1) * \sum_(i < n.+1) x ^ i.
Proof. Admitted.

(**************)
(* Exercise 3 *)
(**************)

Lemma bound_square n : \sum_(i < n) i ^ 2 <= n ^ 3.
Proof.
Admitted.
