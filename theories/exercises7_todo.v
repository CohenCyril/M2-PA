From elpi Require Import elpi.
From HB Require Import structures.
From mathcomp Require Import boot.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module ToyHierarchy.
Declare Scope toy_scope.
Open Scope toy_scope.
Delimit Scope toy_scope with H.
(**md
# Exercise 1.

## Question 1. Define a small hierarchy with Semigroups and Monoids.
*)
HB.mixin Record isMagma (S : Type) := {
   add : S -> S -> S;
}.
HB.structure Definition Magma := { S of isMagma S }.

HB.mixin Record Magma_isUnital (M : Type) & Magma M := {
  zero  : M;
  add0r : forall x, add zero x = x;
  addr0 : forall x, add x zero = x;  
}.
HB.structure Definition UnitalMagma :=
  { M of Magma M & Magma_isUnital M }.


HB.mixin Record Magma_isSemigroup (S : Type) & Magma S := {
   addA : associative (@add S);
}.

HB.factory Record isSemigroup (S : Type) := {
   add : S -> S -> S;
   addA : associative add;
}.
HB.builders Context S & isSemigroup S.
  HB.instance Definition _ := isMagma.Build S add.
  HB.instance Definition _ := @Magma_isSemigroup.Build S addA.
HB.end.

HB.structure Definition Semigroup := { S of isSemigroup S }.
Notation "x + y" := (add x y) : toy_scope.

(**md
## Question 2. Show that bool is a SemiGroup and then a Monoid.
*)
HB.factory Record Semigroup_isMonoid M & isSemigroup M := {
  zero  : M;
  add0r : forall x, add zero x = x;
  addr0 : forall x, add x zero = x;
}.
HB.builders Context M & Semigroup_isMonoid M.
  HB.instance Definition _ := Magma_isUnital.Build M add0r addr0.
HB.end.

HB.factory Record isMonoid M := {
    add : M -> M -> M;
    zero  : M;
    addA : associative add;
    add0r : forall x, add zero x = x;
    addr0 : forall x, add x zero = x;
  }.
HB.builders Context M & isMonoid M.
  HB.instance Definition _ := isSemigroup.Build M addA.
  HB.instance Definition _ := Semigroup_isMonoid.Build M add0r addr0.
HB.end.

HB.structure Definition Monoid := { M of isMonoid M }.

HB.instance Definition _ := isMonoid.Build bool addbA addFb addbF.

Check bool : Monoid.type.

End ToyHierarchy.

(**md
## Question 3. Add Magmas to the hierarchy.
- You will need to ammend the code before the start of question 1.
- However, Everything after [HB.structure Definition SemiGroup] must be left untouched.
*)

(**md
## Question 3 bis. Also add Unital Magmas
- see [the wikipedia page of Semigroups](https://en.wikipedia.org/wiki/Semigroup)
- and [nlab page on Unital Magmas](https://ncatlab.org/nlab/show/unital+magma)
------
*)
From mathcomp Require Import order algebra field zify ring.


Import GRing.Theory.
Local Open Scope ring_scope.
(**md
# Exercise 2.

## Question 1. Define Lie Algebras

- see [the wikipedia definition for example](https://fr.wikipedia.org/wiki/Alg%C3%A8bre_de_Lie)
*)

HB.mixin Record isLieAlgebra R A of GRing.Algebra R A := {
  bracket : A -> A -> A;
  bracket_linear_r : forall x, linear (bracket x);
  bracket_linear_l : forall x, linear (bracket^~ x);
  bracketxx : forall x, bracket x x = 0;
  bracket_jacobi : forall x y z, bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0
}.
#[short(type="lieAlgebraType")]
HB.structure Definition LieAlgebra R := {A of isLieAlgebra R A}.

Notation "'[ x , y ]" := (bracket x y) : ring_scope.

HB.howto bracket GRing.Linear.type.
HB.instance Definition _ (R : ringType) (A : lieAlgebraType R) (x : A) :=
  GRing.isLinear.Build _ _ _ _ (@bracket R A x) (bracket_linear_r x).

Definition bracketr {R : ringType} {A : lieAlgebraType R} (x : A) := bracket^~ x.

HB.instance Definition _ (R : ringType) (A : lieAlgebraType R) (x : A) :=
  GRing.isLinear.Build _ _ _ _ (@bracketr R A x) (bracket_linear_l x).

Definition bracket_Bilinear R (A : lieAlgebraType R) :
   bilinear_isBilinear _ _ _ _ *:%R *:%R (@bracket R A).
Proof.
do !split; [exact: bracket_linear_l | exact: bracket_linear_r].
Qed.
HB.instance Definition _ R A := @bracket_Bilinear R A.

Section Theory.
Variable (R : ringType) (A : lieAlgebraType R).
Implicit Types (x y : A).

Lemma bracketrE x y : bracketr x y = '[y, x]. Proof. by []. Qed.

Lemma bracketC (x y : A) : '[x, y] = - '[y, x].
Proof.
apply/eqP; rewrite -addr_eq0.
have := bracketxx (x + y).
rewrite linearDl/= !linearDr/=.
by rewrite !bracketxx addr0 add0r => ->.
Qed.

End Theory.

(**md
## Question 2.
Show that square matrices form a lie algebra.
*)
Section mx.

Variable (F : comRingType) (n : nat).
Notation gl := 'M[F]_n.+1.
Implicit Types (M N P : gl).

Definition mxbracket M N : gl := M * N - N * M.
Local Notation "'[ x , y ]" := (mxbracket x y) : ring_scope.

Import ssrAC.

Lemma mxbracket_linear_r M : linear (mxbracket M).
Proof.
move=> x /= N P.
rewrite /mxbracket.
rewrite mulrDl mulrDr.
rewrite scalerBr.
rewrite -!scalerCA.
rewrite -!scalerAl.
rewrite !opprD !addrA.
by rewrite (ACl (1 * 3 * 2 * 4)) /=.
Qed.

Lemma mxbracketrr M : '[M, M] = 0.
Admitted.

Lemma mxbracket_jacobi M N P : '[M, '[N, P]] + '[N, '[P, M]] + '[P, '[M, N]] = 0.
Proof.
Admitted.

(* add the appropriate instance here! ***)

End mx.

Fail Check (fun (F : fieldType) n => 'M[F]_n.+1 : lieAlgebraType F).
(**md

# Exercise 3. Monads!

- Define monads and show that some classic monads are monads
- Also redefine monads with `ret`, `bind` _and_ `join`, and define factories with
  just `ret` and `bind` or `ret`, `map` and `join` (and abstract functors away).
*)

HB.mixin Record isMonad (M : Type -> Type) := {
}.
HB.structure Definition Monad := { M of isMonad M }.
Fail Arguments ret {s A}. 
Fail Arguments bind {s A B}. 
Fail Notation "'let' x '<-' u 'in' v" := (bind (fun x => v) u)
  (x name, at level 200).

Axiom funext : forall A B (f g : A -> B), f =1 g <-> f = g.



