Require Import ZArith ssreflect ssrfun.

Class is_monoid M := is_monoid_Build {
  zero  : M;
  add   : M -> M -> M;
  addrA : associative add; (* add is associative. *)
  add0r : forall x, add zero x = x; (* zero is neutral *)
  addr0 : forall x, add x zero = x; (*        wrt add. *)
}.

Record Monoid := MonoidPack {
  sort :> Type;
  Monoid_is_monoid : is_monoid sort
}.

Instance Z_is_monoid : is_monoid Z :=
 is_monoid_Build Z 0%Z Z.add Z.add_assoc Z.add_0_l Z.add_0_r.

Fail Check Z : Monoid.

Check _ : is_monoid Z.

Canonical Z_monoid := MonoidPack Z _.

Check Z : Monoid.
