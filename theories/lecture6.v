(* Lecture 9 -- The SSReflect proof language *)

From Corelib Require Import ssreflect ssrbool ssrfun.
From Corelib Require Import ListDef.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ------------------------------------------------------------------------ *)
(* Prelude: a tiny ssrnat, with the MathComp names (not shown in class)     *)
(* ------------------------------------------------------------------------ *)

Fixpoint eqn m n :=
  match m, n with
  | 0, 0 => true
  | S m, S n => eqn m n
  | _, _ => false
  end.
Notation "m == n" := (eqn m n) (at level 70, no associativity) : nat_scope.
Notation "m != n" := (~~ (m == n)) (at level 70, no associativity) : nat_scope.

Fixpoint leq m n :=
  match m, n with
  | 0, _ => true
  | S _, 0 => false
  | S m, S n => leq m n
  end.
#[warning="-notation-overridden"]
Notation "m <= n" := (leq m n) : nat_scope.
#[warning="-notation-overridden"]
Notation "m < n" := (S m <= n) : nat_scope.

Lemma eqnP m n : reflect (m = n) (m == n).
Proof.
apply: (iffP idP) => [|<-]; last by elim: m.
by elim: m n => [|m IH] [|n] //= /IH ->.
Qed.

Lemma add0n n : 0 + n = n. Proof. by []. Qed.
Lemma addSn m n : S m + n = S (m + n). Proof. by []. Qed.
Lemma addn0 n : n + 0 = n. Proof. by elim: n => //= n ->. Qed.
Lemma addnS m n : m + S n = S (m + n). Proof. by elim: m => //= m ->. Qed.
Lemma addnC m n : m + n = n + m.
Proof. by elim: m => [|m IH] /=; rewrite ?addn0 // addnS IH. Qed.
Lemma addnA m n p : m + (n + p) = m + n + p.
Proof. by elim: m => //= m ->. Qed.

Lemma leqnn n : n <= n. Proof. by elim: n. Qed.
Lemma ltnW m n : m < n -> m <= n.
Proof. by elim: m n => [|m IH] [|n] //= /IH. Qed.
Lemma leq_add2l p m n : (p + m <= p + n) = (m <= n).
Proof. by elim: p. Qed.
Lemma leqNgt m n : (m <= n) = ~~ (n < m).
Proof. by elim: m n => [|m IH] [|n] //=. Qed.

Variant leq_xor_gtn m n : bool -> bool -> Set :=
  | LeqNotGtn of m <= n : leq_xor_gtn m n true false
  | GtnNotLeq of n < m  : leq_xor_gtn m n false true.

Lemma leqP m n : leq_xor_gtn m n (m <= n) (n < m).
Proof. by rewrite leqNgt; case h: (n < m); constructor; rewrite // leqNgt h. Qed.

Definition maxn m n := if m <= n then n else m.

Fixpoint count A (p : A -> bool) (l : list A) :=
  match l with
  | nil => 0
  | cons x l => (if p x then 1 else 0) + count p l
  end.







(* ------------------------------------------------------------------------ *)
(* Slide 0: Objectives                                                      *)
(* ------------------------------------------------------------------------ *)


(*

  - the language (main tactics and flags)
  - the principles (you can write good or bad code in any language)
  - skill: read math-comp files

*)




(* ------------------------------------------------------------------------ *)
(* Slide 1: References                                                      *)
(* ------------------------------------------------------------------------ *)

(*
   The Mathematical Components book, A. Mahboubi and E. Tassi
     https://math-comp.github.io/mcb/
     chapter 2: first steps in formal proofs
     chapter 4: boolean reflection

   The Mathematical Components school, 2022
     https://mathcomp-schools.gitlabpages.inria.fr/2022-12-school/school
     lesson 1, introduction to SSReflect and the MathComp library
       https://www-sop.inria.fr/teams/marelle/MC-2022/lesson1.html
     lesson 4, SSReflect and its idioms
       https://www-sop.inria.fr/teams/marelle/MC-2022/lesson4.html
     exercises
       https://www-sop.inria.fr/teams/marelle/MC-2022/exercise1.html
       https://www-sop.inria.fr/teams/marelle/MC-2022/exercise4.html
     cheat sheet
       https://www-sop.inria.fr/teams/marelle/MC-2022/cheatsheet.pdf

   SSReflect: a proof language designed for large libraries
   (the Four Colour theorem, the Odd Order theorem, MathComp).
*)













(* ------------------------------------------------------------------------ *)
(* Slide 2: Three main tactics: apply, have, rewrite                        *)
(* ------------------------------------------------------------------------ *)

(*   apply: t     backward: the goal is the conclusion of t,
                  the premises of t are the new goals
     have h : P   forward: a new fact P, with its own proof
     rewrite e    replace, in the goal, the left side of the equation e
                  with its right side 
                  
*)

Lemma ex3_apply (A B C : Prop) (hAB : A -> B) (hBC : B -> C) (a : A) : C.
Proof.
apply: hBC. 
apply: hAB.
apply: a.
Qed.

Lemma ex3_have (A B C : Prop) (hAB : A -> B) (hBC : B -> C) (a : A) : C.
Proof.
have b : B by apply: hAB.
have c : C by apply: hBC.
apply: c.
Qed.

Lemma ex3_rewrite m n : m + n + 0 = n + m.
Proof.
rewrite addn0. 
rewrite addnC.
by [].
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 3: Proof Style: Signal vs noise                                    *)
(* ------------------------------------------------------------------------ *)

(*

  - trivial vs important
  - named command vs symmbolic command
  - names are IMPORTANT
  - silly proofs should be short in a polished library
    - UI pain is still there in 2026, but I'm optimistic

*)


(* noise: names chosen by the system, steps that only move things around *)
Lemma ex2_noise (A B C : Prop) : (A -> B) -> (B -> C) -> A /\ A -> C.
Proof.
intros H H0 H1.
destruct H1.
apply H0.
apply H.
assumption.
Qed.

(* signal: one line, each piece is a step of the paper proof *)
Lemma ex2 (A B C : Prop) : (A -> B) -> (B -> C) -> A /\ A -> C.
Proof. move=> hAB hBC [a _]; apply: hBC (hAB a). Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 4: Scripts break, they should break early                          *)
(* ------------------------------------------------------------------------ *)

(* "by" closes the goal, or fails *)
Lemma ex3 m n : m + n = n + m /\ 0 + n = n.
Proof.
split.
  Fail by [].
  by rewrite addnC.
by [].
Qed.














(* ------------------------------------------------------------------------ *)
(* Slide 5: The goal is a stack                                             *)
(* ------------------------------------------------------------------------ *)

(*   tac: a b    push a and b onto the stack (generalize)
     tac=> a b   pop them into the context (intro)
     move        the tactic that does nothing *)

Lemma ex4 (A B : Prop) : A -> B -> A /\ B.
Proof.
move=> a.         (* pop A *)

move: a.          (* push it back *)

move=> a b.
by split.
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 6: Defective tactics: case and apply on the top of the stack       *)
(* ------------------------------------------------------------------------ *)

(*   case        case analysis on the top of the stack
     case: x     push x, then case        (the same as  move: x; case)
     apply       apply the top of the stack, the goal is its conclusion
     apply: t    push t, then apply       (the same as  move: t; apply) *)

Lemma ex_case (A B : Prop) : A /\ B -> B /\ A.
Proof.
case.                   (* A /\ B is on top:  A -> B -> B /\ A *)
move=> a b.
by split.
Qed.

Lemma ex_case' (A B : Prop) (ab : A /\ B) : B /\ A.
Proof.
case: ab.               (* push ab, then case:  A -> B -> B /\ A *)
move=> a b.
by split.
Qed.

Lemma ex_apply (B C : Prop) (b : B) : (B -> C) -> C.
Proof.
apply.                  (* B -> C is on top: the new goal is B *)
by [].
Qed.

Lemma ex_apply' (B C : Prop) (b : B) (hBC : B -> C) : C.
Proof.
apply: hBC.             (* push hBC, then apply: the new goal is B *)
by [].
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 7: Intro patterns                                                  *)
(* ------------------------------------------------------------------------ *)

(*   x        a name           _         forget
     [a | b]  case, branches   [a b]     case, components
     -> <-    rewrite, forget  // /= //= close trivial goals, simplify *)

Lemma ex5 (A B C : Prop) : A /\ B \/ A /\ C -> A.
Proof. by case=> [[a _]|[a _]]. Qed.

Lemma ex5' m n : n = m -> m + 0 = n.
Proof. by move=> ->; rewrite addn0. Qed.

Lemma ex5'' n : (n == 0) = false -> exists m, n = S m.
Proof. by case: n => [|m] // _; exists m. Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 8: Push, then work                                                 *)
(* ------------------------------------------------------------------------ *)

Fixpoint add_acc m n :=
  match m with
  | 0 => n
  | S m => add_acc m (S n)
  end.

(* the induction hypothesis is too weak if n is in the context *)
Lemma ex6_weak m n : add_acc m n = m + n.
Proof.
elim: m => [|m IH] //=.

Fail rewrite IH.
Abort.

(* push n before the induction: the hypothesis is "forall n" *)
Lemma ex6 m n : add_acc m n = m + n.
Proof.
elim: m n => [|m IH] n //=.

by rewrite IH addnS.
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 9: Conventions that show the structure                             *)
(* ------------------------------------------------------------------------ *)

(* - close the small goals first, with "by", so the main goal comes last
   - indent only when two or more goals are open
   - one line for one idea *)

Lemma ex8 (A B : Prop) (a : A) (b : B) : (A /\ B) /\ (B /\ A).
Proof.
split.
  by split.                  (* two goals open: indent *)
split; last by [].
by apply: b.
Qed.

(* the small goals do not always come first: rotate the goals
     tac; last first      reverse the order of the goals
     tac; last n first    the last n goals come first
     tac; first n last    the first n goals go to the end *)

Lemma ex8' (A B C : Prop) (hA : B -> A) (b : B) (f : A -> B -> C) : C.
Proof.
apply: f; last first.        (* the goals are now B, A *)
  by [].
by apply: hA.
Qed.

Lemma ex8'' (A B C D : Prop) (hA : B -> A) (b : B) (c : C)
  (f : A -> B -> C -> D) : D.
Proof.
apply: f; last 2 first.      (* the goals are now B, C, A *)
  by [].
  by [].
by apply: hA.
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 10: rewrite chains                                                 *)
(* ------------------------------------------------------------------------ *)

(*   rewrite e1 -e2 !e3 ?e4 //     -e  right to left
                                   !e  as many times as possible (at least 1)
                                   ?e  as many times as possible (maybe 0) *)

Lemma ex9 m n p : m + (n + p) + 0 = n + (m + p).
Proof. by rewrite addn0 !addnA (addnC m). Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 11: Where to rewrite: patterns                                     *)
(* ------------------------------------------------------------------------ *)

Lemma ex10 m n p : m + (n + p) = m + (p + n).
Proof.
rewrite addnC.                  (* the first match: m + (n + p) *)

Abort.

Lemma ex10' m n p : m + (n + p) = m + (p + n).
Proof.
rewrite [n + _]addnC.           (* a term pattern *)
by [].
Qed.

Lemma ex10'' m n p : m + (n + p) = m + (p + n).
Proof.
rewrite [X in _ + X = _]addnC.  (* a context pattern: X marks the spot *)
by [].
Qed.

Lemma ex10''' m n p : m + (n + p) = m + (p + n).
Proof.
rewrite [in RHS]addnC.          (* only in the right hand side *)

Abort.

(* occurrence numbers like {2} count matches in the current goal:
   use them as a last resort *)













(* ------------------------------------------------------------------------ *)
(* Slide 12: The same patterns elsewhere                                    *)
(* ------------------------------------------------------------------------ *)

Lemma ex11 m n : (m + n) + (m + n) = 2 * (m + n).
Proof.
set x := (m + _).               (* name a subterm, everywhere *)

by rewrite /= addn0.
Qed.

Lemma ex11' m n : (m + n) + (m + n) = 2 * (m + n).
Proof.
move: (m + n) => x.             (* generalize a subterm *)

by rewrite /= addn0.
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 13: small scale automation: bool vs Prop                           *)
(* ------------------------------------------------------------------------ *)

Print is_true.                  (* fun b => b = true, a coercion *)
Check (3 <= 7 : Prop).

(* a boolean statement is proved by computation *)
Lemma ex12 : 3 <= 7.
Proof. by []. Qed.

(* an inductive predicate needs a proof tree *)
Lemma ex12' : le 3 7.
Proof.
Fail by [].
by repeat constructor.
Qed.

(* small-scale reflection: the idea of lecture 8, at a smaller scale *)













(* ------------------------------------------------------------------------ *)
(* Slide 14: reflect P b                                                    *)
(* ------------------------------------------------------------------------ *)

Print reflect.
Check andP.
Check orP.
Check eqnP.

(* a view in an intro pattern: from bool to Prop *)
Lemma ex13 (a b : bool) : a && b -> b.
Proof. by move=> /andP[_ hb]. Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 15: Views on the goal and on the hypotheses                        *)
(* ------------------------------------------------------------------------ *)

(* on the goal: from Prop to bool *)
Lemma ex14 (a b : bool) : a -> b -> a && b.
Proof. by move=> ha hb; apply/andP; split. Qed.

(* the same lemma, used in both directions (view hints elimT, introT) *)
Lemma ex14' m n : m == n -> n == m.
Proof. by move/eqnP => ->; apply/eqnP. Qed.

(* any lemma A -> B is a view *)
Lemma ex14'' (A B : Prop) (f : A -> B) : A -> B /\ B.
Proof. by move=> /f b; split. Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 16: Chaining views and patterns                                    *)
(* ------------------------------------------------------------------------ *)

Lemma ex15 m n (b : bool) : (m == n) && (b || false) -> b /\ m = n.
Proof. by move=> /andP[/eqnP-> /orP[hb|//]]. Qed.

(* the same, with have: a forward step, and a pattern on the new fact *)
Lemma ex15' (a b c : bool) : a -> (a -> b && c) -> c.
Proof.
move=> ha habc.
have /andP[_ hc] : b && c by apply: habc.
by apply: hc.
Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 17: Inductives with indexes, and their elimination                 *)
(* ------------------------------------------------------------------------ *)

(* parameters are fixed for all constructors, indexes change from one
   constructor to the other *)
Print reflect.          (* P is a parameter, the bool is an index *)

Check reflect_ind.
(* forall (P : Prop) (Q : forall b : bool, reflect P b -> Prop),
     (forall p : P, Q true (ReflectT P p)) ->
     (forall n : ~ P, Q false (ReflectF P n)) ->
     forall (b : bool) (r : reflect P b), Q b r
   the motive Q is a function of the index b: each branch has to prove Q
   at the index of its constructor (true or false) *)

(* case: on a proof of reflect P (a && b) finds the index a && b in the
   goal, abstracts it, and gives each branch the goal at its own index *)
Lemma ex_index (a b : bool) : (a && b) || ~~ (a && b).
Proof.
case: andP => [hab|nhab].
  Show.                 (* a && b is now true, and hab : a /\ b *)
  by [].
Show.                   (* a && b is now false, and nhab : ~ (a /\ b) *)
by [].
Qed.

(* eq is an inductive with an index too: eq_ind is its elimination rule,
   and rewrite uses it *)
Print eq.
Check eq_ind.













(* ------------------------------------------------------------------------ *)
(* Slide 18: Spec lemmas: case analysis that rewrites the goal              *)
(* ------------------------------------------------------------------------ *)

Print leq_xor_gtn.
Check leqP.

(* noise: case on the boolean, then recover the facts by hand *)
Lemma ex16_noise m n : n <= maxn m n.
Proof.
rewrite /maxn.
destruct (m <= n) eqn:E.
- apply: leqnn.
- apply: ltnW.
  rewrite leqNgt in E.
  by move/negbFE: E.
Qed.

(* signal: the spec replaces m <= n and n < m with true and false, and
   gives the right fact in each branch *)
Lemma ex16 m n : n <= maxn m n.
Proof.
rewrite /maxn.
case: (leqP m n) => [_|h].
  by apply: leqnn.
by apply: ltnW.
Qed.

(* ifP: the same for if-then-else *)
Lemma ex16' (b : bool) : if b then b else ~~ b.
Proof. by case: ifP => ->. Qed.













(* ------------------------------------------------------------------------ *)
(* Slide 19: Putting it together                                            *)
(* ------------------------------------------------------------------------ *)

Lemma count_cat_noise A (p : A -> bool) l1 l2 :
  count p (l1 ++ l2) = count p l1 + count p l2.
Proof.
induction l1.
- simpl. reflexivity.
- simpl. rewrite IHl1. destruct (p a).
  + simpl. reflexivity.
  + simpl. reflexivity.
Qed.

(* names chosen by us, trivial goals closed by // *)
Lemma count_cat_step1 A (p : A -> bool) l1 l2 :
  count p (l1 ++ l2) = count p l1 + count p l2.
Proof.
elim: l1 => [|x l1 IH] //=.
rewrite IH.
by case: (p x).
Qed.











(* ------------------------------------------------------------------------ *)
(* Slide 20: Wrap-up                                                        *)
(* ------------------------------------------------------------------------ *)

(*
   - the goal is a stack:  tac: pushes, tac=> pops, move does nothing
   - patterns say where to act, instead of counting occurrences
   - views move between bool and Prop: reflect P b, apply/V, move/V, /V
   - spec lemmas do the case analysis and the rewriting at once
   - signal, not noise: one line for one step of the paper proof

*)
