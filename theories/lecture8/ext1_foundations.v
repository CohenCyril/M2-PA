(**md

# The issue
*)

From mathcomp Require Import boot zify.
From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Stdlib Require Import ClassicalFacts Description.

Definition f1 : nat -> nat := fun n => n.
Definition f2 : nat -> nat := fun n => n + 0.

Lemma f1_eq_f2 : f1 = f2.
Abort. (* impossible *)

Lemma f1_eq_f2_pointwise : forall n, f1 n = f2 n.
Proof.
rewrite /f1 /f2 => n; lia.
Qed.


Inductive nat_copy := O_copy | S_copy of nat_copy.
(**

A /\ B = B /\ A is not provable
exist _ x p = exist _ x q with p, q : P x arbitrary proofs, is not provable
nat = nat_copy is not provable
...
*)

(**

Outline
- part1: Recover extensionality using Axioms
  + part1a: In a normal Rocq: funext, propext & quotients
  + part1b: In HoTT: univalence -> (A ≃ B) ≃ (A = B)
- part2: Recover extensionality using Setoids
- part3: Extensionality by construction (mathcomp)

# part1a: Recover extensionality using Axioms

## Functional extensionality.
*)


About functional_extensionality.
About functional_extensionality_dep.

(* functional_extensionality_dep : *)
(* forall {A : Type} {B : A -> Type}  *)
(*   (f g : forall x : A, B x), (forall x : A, f x = g x) -> *)
(*   f = g. *)

Notation funext := functional_extensionality_dep.

Lemma f1_eq_f2 : f1 = f2.
Proof.
apply/funext => n.
exact: f1_eq_f2_pointwise.
Qed.


(**
## Propositional extensionlity.

 *)

About propositional_extensionality.

(* propositional_extensionality :
  forall P Q : Prop, P <-> Q -> P = Q *)

Notation propext := propositional_extensionality.

Lemma conjC (P Q : Prop) : (P /\ Q) = (Q /\ P).
Proof.
apply/propext.
tauto. (* NJ1 tautologies* *)
Qed.

Lemma proof_irr (P : Prop) (p q : P) : p = q.
Proof.
apply/ext_prop_dep_proof_irrel_cic.
exact/propext.
Qed.

Lemma predext (A : Type) (P Q : A -> Prop) :
  (forall x, P x <-> Q x) -> P = Q.
Proof.
move=> PQ.
apply/funext=> x.
exact/propext/PQ.
Qed.

Lemma sigext (A : Type) (P : A -> Prop)
  (x y : {a | P a}) : proj1_sig x = proj1_sig y -> x = y.
Proof.
case: x y => [a Pa] [b] /= /[swap] <- Pa'.
by rewrite (proof_irr _ Pa Pa').
Qed.

About constructive_definite_description.

(* constructive_definite_description : *)
(*   forall [A : Type] (P : A -> Prop), *)
(*     (exists ! x : A, P x) -> {x : A | P x} *)

Require Import Setoid Morphisms.

Section Quotient.

Context {A : Type} (R : A -> A -> Prop) `{Req : Equivalence A R}.

Definition is_class (c : A -> Prop) : Prop := exists x, c = R x.

Definition quot : Type := { c : A -> Prop | is_class c }.

Definition cls (x : A) : quot :=
  @exist _ is_class (R x)
   (@ex_intro _ (fun y => R x = R y) _ erefl).

Lemma cls_sound x y : R x y -> cls x = cls y.
Proof.
move=> Rxy.
apply/sigext => /=.
apply/predext => z.
split.
move=> Rxz.
  by transitivity x => //; symmetry.
move=> Ryz.
by transitivity y .
Qed.

Lemma cls_exact x y : cls x = cls y -> R x y.
Admitted.

Lemma quot_ind (P : quot -> Prop) :
  (forall x : A, P (cls x)) -> forall q : quot, P q.
Admitted.

Context {B : Type} (f : A -> B)
  (f_resp : forall x y, R x y -> f x = f y).

Lemma lift_unique (q : quot) :
  exists! b : B, exists x, proj1_sig q = R x /\ f x = b.
Admitted.

Definition lift (q : quot) : B :=
  proj1_sig (constructive_definite_description _ (lift_unique q)).

Lemma lift_cls x : lift (cls x) = f x.
Proof. Admitted.

End Quotient.

Definition Zrel (p q : nat * nat) : Prop :=
  fst p + snd q = fst q + snd p.

(* Exercice: Build Z as a quotient of nat * nat by Zrel *)
