Require Import ZArith ssreflect ssrfun.

Record Monoid := MonoidPack {
  sort : Type;
  zero  : sort;
  add   : sort -> sort -> sort;
  addrA : associative add; (* add is associative. *)
  add0r : forall x, add zero x = x; (* zero is neutral *)
  addr0 : forall x, add x zero = x; (*        wrt add. *)
    
}.

Definition Z_is_monoid :=
  MonoidPack Z 0%Z Z.add Z.add_assoc Z.add_0_l Z.add_0_r.

Fail Check Z : Monoid.
