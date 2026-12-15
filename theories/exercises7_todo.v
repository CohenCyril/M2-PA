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
HB.mixin Record isSemigroup (S : Type) := {
}.
HB.structure Definition Semigroup := { S of isSemigroup S }.
Fail Notation "x + y" := (add x y) : toy_scope.

(**md
## Question 2. Show that bool is a SemiGroup and then a Monoid.
*)
Fail HB.instance Definition _ := isSemigroup.Build bool addb addbA.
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
}.
#[short(type="lieAlgebraType")]
HB.structure Definition LieAlgebra R := {A of isLieAlgebra R A}.

Notation "'[ x , y ]" := (bracket x y) : ring_scope.

HB.howto bracket GRing.Linear.type.
(**md
Uncomment this when you're done
*)
(*
HB.instance Definition _ (R : ringType) (A : lieAlgebraType R) (x : A) :=
  GRing.linear_isLinear.Build _ _ _ _ (@bracket R A x) (bracket_linear_r x).

Definition bracketr {R : ringType} {A : lieAlgebraType R} (x : A) := bracket^~ x.

HB.instance Definition _ (R : ringType) (A : lieAlgebraType R) (x : A) :=
  GRing.linear_isLinear.Build _ _ _ _ (@bracketr R A x) (bracket_linear_l x).

Section Theory.
Variable (R : ringType) (A : lieAlgebraType R).
Implicit Types (x y : A).

Lemma bracketrE x y : bracketr x y = '[y, x]. Proof. by []. Qed.

Lemma bracketC (x y : A) : '[x, y] = - '[y, x].
Proof.
(* prove me *)
Admitted.

End Theory.
#*)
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

Lemma mxbracket_linear_r M : linear (mxbracket M).
Proof.
Admitted.

Lemma mxbracket_linear_l M : linear (mxbracket^~ M).
Proof.
Admitted.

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



