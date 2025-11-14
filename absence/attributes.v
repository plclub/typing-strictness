Require Export strictness.common.fin_util. 
From Coq Require Import FunctionalExtensionality.
From Hammer Require Import Tactics.
Require Import Coq.Logic.Eqdep_dec.
Require Import Arith.
From Coq Require Export PeanoNat.
Require Import Psatz.

(* attributes *)

Create HintDb attributes.

Inductive attr : Type :=
    | Unused
    | Lazy 
    | Strict
    | Unknown.

Definition attr_eqb (c1 c2 : attr) := 
    match c1, c2 with 
    | Unused, Unused => true 
    | Lazy, Lazy => true 
    | Strict, Strict => true 
    | Unknown, Unknown => true 
    | _, _ => false
    end.

Notation "c1 C==? c2" := (attr_eqb c1 c2) (at level 60).

Fact attr_eqb_true (c : attr) :
    c C==? c = true.
Proof. destruct c; auto. Qed.

Fact attr_eqb_eq (c d : attr) :
    c C==? d = true <-> c = d.
Proof. split; intros; destruct c, d; auto; simpl in *; congruence. Qed.   

Fact attr_eqb_neq (c d : attr) :
    c C==? d = false <-> c <> d.
Proof. split; intros; destruct c, d; auto; simpl in *; congruence. Qed.   

Fact attr_eqb_dec (c d : attr) : {c = d} + {c <> d}.
Proof.
    destruct (c C==? d) eqn:h.
    + rewrite attr_eqb_eq in h. auto.
    + rewrite attr_eqb_neq in h. auto.
Qed.

(* 
    U 
    |
    L   S
     \ /
      ? 
*)

Definition attr_le (c1 c2 : attr) := 
    match c1, c2 with 
    | Unknown, _ => True 
    | Lazy, Unused => True 
    | Unused, Unused => True
    | Lazy, Lazy => True 
    | Strict, Strict => True 
    | _, _ => False 
    end.

Notation "c1 C<= c2" := (attr_le c1 c2) (at level 60).

Lemma attr_le_refl (c : attr) : c C<= c.
Proof. destruct c; simpl; auto. Qed.

Lemma attr_le_strict (c1 c2 : attr) : 
    c1 C<= c2 -> 
    c1 = Strict -> 
    c2 = Strict.
Proof. intros. subst. destruct c2; simpl in *; auto. contradiction. contradiction. contradiction. Qed.

Lemma attr_le_nonstrict (c1 c2 : attr) : 
    c1 C<= c2 -> 
    c2 <> Strict -> 
    c1 <> Strict.
Proof. intros. subst. destruct c1, c2; simpl in *; auto. congruence. congruence. congruence. Qed.

Lemma all_ge_unknown (c : attr) : 
    Unknown C<= c.
Proof.
    destruct c; simpl; auto.
Qed.

Definition lazify_attr (c : attr) :=
    match c with 
    | Unused => Unused
    | _ => Lazy 
    end. 

Lemma lazify_attr_le c1 c2 : 
    c1 C<= c2 ->
    lazify_attr c1 C<= lazify_attr c2.
Proof.
    destruct c1, c2; simpl; auto.
Qed.

Lemma lazify_attr_idem c : lazify_attr c = lazify_attr (lazify_attr c).
Proof.
    destruct c; simpl; auto.
Qed.

Definition attr_stricter (c1 c2 : attr) := 
    match c1, c2 with 
    | Strict, _ => True 
    | Unknown, _ => True 
    | _, Lazy => True
    | _, Unused => True
    | _, _ => False 
    end.

Notation "c1 'S<=' c2" := (attr_stricter c1 c2) (at level 60).

Lemma attr_stricter_refl (c : attr) : c S<= c.
Proof. destruct c; simpl; auto. Qed.

Lemma lazify_attr_stricter c : c S<= lazify_attr c.
Proof.
    destruct c; simpl; auto.
Qed.

Lemma attr_stricter_nonlazy (c1 c2 : attr) : 
    c1 S<= c2 -> 
    c2 <> Lazy ->
    c2 <> Unused -> 
    c1 <> Lazy /\ c1 <> Unused.
Proof. intros. subst. destruct c1, c2; simpl in *; auto; split; congruence. Qed.

Lemma le_implies_stricter (c1 c2 : attr) : 
    c1 C<= c2 -> 
    c1 S<= c2.
Proof.
    unfold attr_le, attr_stricter.
    destruct c1, c2; simpl in *; auto.
Qed.

Definition attr_add (c1 c2 : attr) : attr :=
    match c1, c2 with
    | Unused, c2 => c2 
    | c1, Unused => c1
    | Lazy, c2 => c2
    | c1, Lazy => c1 
    | _, Strict => Strict 
    | Strict, _ => Strict
    | _, _ => Unknown
    end.

Notation "c C+ d" := (attr_add c d) (at level 60).

Fact lazify_attr_add : forall c1 c2,
    lazify_attr (c1 C+ c2) = lazify_attr c1 C+ lazify_attr c2.
Proof.
    intros. destruct c1, c2; auto.
Qed.

Fact cadd_zero_ident_r : forall c, c C+ Unused = c.
Proof. destruct c; auto. Qed.

Fact cadd_idem : forall c, c C+ c = c.
Proof. destruct c; auto. Qed.

Fact cadd_sym : forall c1 c2, c1 C+ c2 = c2 C+ c1.
Proof. destruct c1, c2; auto. Qed.

Fact cadd_assoc : forall c1 c2 c3, c1 C+ (c2 C+ c3) = (c1 C+ c2) C+ c3.
Proof. destruct c1, c2, c3; auto. Qed.

Fact cadd_zero_ident_l : forall c, Unused C+ c = c.
Proof. simpl. destruct c; auto. Qed.

Fact cadd_strict_annihil_l : forall c, Strict C+ c = Strict.
Proof. intros; destruct c; auto. Qed.

Fact cadd_strict_annihil_r : forall c, c C+ Strict = Strict.
Proof. intros; destruct c; auto. Qed.

Fact cadd_and : forall c d, c C+ d = Unused <-> c = Unused /\ d = Unused.
Proof. 
    intros. split; destruct c, d; auto; intros; simpl in *; try congruence;
    try destruct H; try congruence. 
Qed.

(* attrect vectors *)

Definition attrs n : Type := fin n -> attr.

Definition ren_env {A n n'} (γ : fin n -> A) (ξ : fin n' -> fin n) : fin n' -> A :=
    fun fn => γ (ξ fn).

Lemma scons_inversion {n A} (γ : fin (S n) -> A) :
    γ = γ None .: ren_env γ shift.
Proof.
    apply functional_extensionality. intros i.
    destruct i; simpl in *; auto.
Qed. 

Fact ren_env_is_ren {n m} (ξ : fin n -> fin m) (γm : attrs m): 
    ren_match ξ (ren_env γm ξ) γm.
Proof. unfold ren_match, ren_env. auto. Qed.

Lemma ren_match_determinstic {n m} q (ξ : fin n -> fin m) (γn : attrs n) (γm1 γm2 : attrs m) :
    default_or_preimage q γm1 ξ -> default_or_preimage q γm2 ξ ->
    ren_match ξ γn γm1 -> ren_match ξ γn γm2 -> γm1 = γm2.
Proof.
    unfold ren_match, default_or_preimage. intros. apply functional_extensionality. intros.
    specialize (H x). specialize (H0 x). destruct H, H0. 
    + rewrite H. rewrite H0. auto.
    + destruct H0. subst. rewrite <-H1. rewrite <-H2. auto. 
    + destruct H. subst. rewrite <-H1. rewrite <-H2. auto.
    + destruct H. subst. rewrite <-H1. rewrite <-H2. auto.
Qed.

Definition unused_vector {n} : attrs n := fun _ => Unused.
Definition strictvector {n} : attrs n := fun _ => Strict.

Fact unused_vector_cons n : Unused .: @unused_vector n = unused_vector.
Proof.
    apply functional_extensionality. intros. destruct x; auto.
Qed.

Fact default_or_preimage_exists {n m} (ξ : fin n -> fin m): 
    exists γ, default_or_preimage Unused γ ξ.
Proof. 
    unfold default_or_preimage. exists unused_vector. intros. left. 
    unfold unused_vector. eauto.
Qed.

Definition attr_vector_add {n} (γ1 γ2 : attrs n) : attrs n := 
    fun fn => γ1 fn C+ γ2 fn.

Notation "c γ+ d" := (attr_vector_add c d) (at level 60).

Fact cvec_add_zeroes_ident_r : forall n (γ : attrs n), γ γ+ unused_vector = γ.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold unused_vector, attr_vector_add. apply cadd_zero_ident_r.
Qed.

Fact cvec_add_zeroes_ident_l : forall n (γ : attrs n), unused_vector γ+ γ = γ.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold unused_vector, attr_vector_add. apply cadd_zero_ident_l.
Qed.

Fact cvec_add_zeroes_both : forall n (γ1 γ2 : attrs n), 
    unused_vector = γ1 γ+ γ2 <-> γ1 = unused_vector /\ γ2 = unused_vector.
Proof. 
    unfold unused_vector. split; intros.
    - split; apply functional_extensionality; intros; apply equal_f with (x:=x) in H; 
      unfold attr_vector_add in H; symmetry in H; rewrite cadd_and in H; firstorder.
    - destruct H. apply functional_extensionality. intros. rewrite H. rewrite H0.
      unfold attr_vector_add. rewrite cadd_zero_ident_r. auto.
Qed.

Fact cvec_add_idem : forall n (γ : attrs n), γ γ+ γ = γ.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold unused_vector, attr_vector_add. apply cadd_idem.
Qed.

Fact cvec_add_idem_sides : forall n (γ γ' γ'': attrs n), 
    γ' = γ ->
    γ'' = γ ->
    γ' γ+ γ'' = γ.
Proof. 
    intros. subst. apply cvec_add_idem.
Qed.

Fact cvec_add_sym : forall n (γ1 γ2 : attrs n), γ1 γ+ γ2 = γ2 γ+ γ1.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold unused_vector, attr_vector_add. apply cadd_sym.
Qed.

Fact cvec_add_assoc : forall n (γ1 γ2 γ3 : attrs n), γ1 γ+ (γ2 γ+ γ3) = (γ1 γ+ γ2) γ+ γ3.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold unused_vector, attr_vector_add. apply cadd_assoc.
Qed.

Fact cvec_add_ren : forall n m (γ1 γ2 γ3 : attrs n) (ξ : ren m n), 
    γ1 = γ2 γ+ γ3 ->
    ren_env γ1 ξ = ren_env γ2 ξ γ+ ren_env γ3 ξ.
Proof. 
    unfold ren_env, attr_vector_add. intros. 
    apply functional_extensionality. intros. 
    erewrite H; eauto. 
Qed.

Fact cvec_add_cons : forall n (q1 q2 : attr) (γ1 γ2 : attrs n), 
    ((q1 C+ q2) .: (γ1 γ+ γ2)) = (q1 .: γ1) γ+ (q2 .: γ2).
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold attr_vector_add. destruct x; simpl; auto.
Qed.

Definition attr_vector_le {n} (γ1 γ2 : attrs n) : Prop := forall fn, 
    γ1 fn C<= γ2 fn.

Notation "γ1 γ<= γ2" := (attr_vector_le γ1 γ2) (at level 50).

Fact attr_vector_le_scons n (γ1 γ2 : attrs n) q1 q2 : 
    γ1 γ<= γ2 ->
    q1 C<= q2 ->
    (q1 .: γ1) γ<= (q2 .: γ2).
Proof.
    intros. intros i. destruct i; simpl; eauto.  
Qed. 

Fact attr_vector_le_trans n (γ1 γ2 γ3 : attrs n) : 
    γ1 γ<= γ2 ->
    γ2 γ<= γ3 ->
    γ1 γ<= γ3.
Proof.
   unfold attr_vector_le, attr_le. intros.
   specialize (H fn). specialize (H0 fn). destruct (γ1 fn), (γ2 fn), (γ3 fn); auto. 
Qed. 

Fact attr_vector_le_sum_distrib_l n (γ1 γ2 γ3 : attrs n) : 
    γ2 γ<= γ3 ->
    (γ1 γ+ γ2) γ<= (γ1 γ+ γ3).
Proof.
   unfold attr_vector_le, attr_vector_add, attr_add, attr_le. intros.
   specialize (H fn). destruct (γ1 fn), (γ2 fn), (γ3 fn); auto. 
Qed. 

Fact attr_vector_le_sum_distrib_r n (γ1 γ2 γ3 : attrs n) : 
    γ2 γ<= γ3 ->
    (γ2 γ+ γ1) γ<= (γ3 γ+ γ1).
Proof.
   unfold attr_vector_le, attr_vector_add, attr_add, attr_le. intros.
   specialize (H fn). destruct (γ1 fn), (γ2 fn), (γ3 fn); auto. 
Qed. 

Fact attr_vector_le_refl n (γ : attrs n) :
    γ γ<= γ.
Proof.
    intros. unfold attr_vector_le. intros. apply attr_le_refl.
Qed.

Definition lazify_attrs {n} (γ : attrs n) := 
    fun fn => lazify_attr (γ fn).

Fact lazify_cons : forall n (q : attr) (γ : attrs n), 
   lazify_attrs (q .: γ) = lazify_attr q .: lazify_attrs γ.
Proof. 
    intros. apply functional_extensionality. intros. 
    unfold lazify_attrs. destruct x; simpl; auto.
Qed.

Lemma lazify_attrs_idem {n} (γ : attrs n) : lazify_attrs γ = lazify_attrs (lazify_attrs γ).
Proof.
    apply functional_extensionality. intros. 
    unfold lazify_attrs. apply lazify_attr_idem. 
Qed.

Lemma lazify_attrs_ren {n m} (ξ : ren m n) (γ : attrs n) : 
    lazify_attrs (ren_env γ ξ) = ren_env (lazify_attrs γ) ξ. 
Proof.
    apply functional_extensionality. intros. 
    unfold lazify_attrs, ren_env. auto.
Qed.

Fact attr_vector_lazify_le {n}  (γ γ' : attrs n) :
    γ γ<= γ' ->
    lazify_attrs γ γ<= lazify_attrs γ'.
Proof.
    intros H i. unfold lazify_attrs in *. apply lazify_attr_le. apply H.
Qed.

Lemma cvec_lazy_add : forall n (γ1 γ2 : attrs n),
  lazify_attrs γ1 = lazify_attrs γ1 γ+ lazify_attrs γ2 ->
  γ1 = γ1 γ+ lazify_attrs γ2.
Proof.
  intros. unfold lazify_attrs, attr_vector_add in *.
  apply functional_extensionality. intros x. 
  apply equal_f with (x:=x) in H. 
  destruct (γ1 x), (γ2 x); simpl in *; try congruence; auto.
Qed.

Lemma add_lazy_idem : forall n (γ : attrs n),
  γ = γ γ+ lazify_attrs γ.
Proof.
  intros. unfold lazify_attrs, attr_vector_add in *.
  apply functional_extensionality. intros x. 
  destruct (γ x); auto.
Qed.

Definition attr_vector_stricter {n} (γ1 γ2 : attrs n) : Prop := forall fn, 
    γ1 fn S<= γ2 fn.

Notation "γ1 γS<= γ2" := (attr_vector_stricter γ1 γ2) (at level 50).

Fact attr_vector_stricter_lazify {n}  (γ : attrs n) :
    γ γS<= lazify_attrs γ.
Proof.
    intros i. apply lazify_attr_stricter.
Qed.

Fact attr_vector_stricter_sum_both n (γ1 γ2 γ3 : attrs n) : 
    γ1 γS<= (γ2 γ+ γ3) <->
    γ1 γS<= γ2 /\ γ1 γS<= γ3.
Proof.
   unfold attr_vector_stricter, attr_vector_add, attr_add, attr_stricter. split. intros.
   split; intros; specialize (H fn); destruct (γ1 fn), (γ2 fn), (γ3 fn); auto.
   intros. destruct H. 
   specialize (H fn); specialize (H0 fn); destruct (γ1 fn), (γ2 fn), (γ3 fn); auto.
Qed. 

Fact attr_vector_stricter_refl n (γ : attrs n) :
    γ γS<= γ.
Proof.
    intros. unfold attr_vector_stricter. intros. apply attr_stricter_refl.
Qed.

Fact attr_vector_stricter_trans n (γ1 γ2 γ3 : attrs n) : 
    γ1 γS<= γ2 ->
    γ2 γS<= γ3 ->
    γ1 γS<= γ3.
Proof.
   unfold attr_vector_stricter, attr_stricter. intros.
   specialize (H fn). specialize (H0 fn). destruct (γ1 fn), (γ2 fn), (γ3 fn); auto. 
Qed. 

Fact attr_vector_le_implies_stricter n (γ1 γ2 : attrs n) :
    γ1 γ<= γ2 ->
    γ1 γS<= γ2.
Proof.
    intros. intros i. specialize (H i). apply le_implies_stricter. auto.
Qed.

Fact lazify_attrs_add n (γ1 γ2 : attrs n) :
    lazify_attrs (γ1 γ+ γ2) = lazify_attrs γ1 γ+ lazify_attrs γ2.
Proof.
    apply functional_extensionality. unfold lazify_attrs, attr_vector_add. intros; simpl.
    apply lazify_attr_add.
Qed.

Definition down_attrs {n} (γ : attrs (S n)) : attrs n := ren_env γ shift.

Notation "'γ↓' γ" := (down_attrs γ) (at level 85). 

Definition env_set {n} {A : Type} (ϕ : fin n -> A) (i : fin n) (a : A) :=
    fun fn => if fin_eqb i fn then a else ϕ fn.

Notation "ϕ <- a @ i " := (env_set ϕ i a) (at level 70).

Fact env_set_diff_index : forall n A (ϕ : fin n -> A) (i j : fin n) (a : A),
  i <> j -> 
  ϕ j = (ϕ <- a@i) j.
Proof. 
  intros. unfold env_set. destruct (fin_eqb i j) eqn:h.
  - apply fin_eqb_eq in h. contradiction.
  - auto.
Qed.

Fact env_set_same_index : forall n A (ϕ : fin n -> A) (i : fin n) (a : A),
  (ϕ <- a @ i) i = a.
Proof. 
  intros. unfold env_set. rewrite fin_eqb_true. auto.
Qed.

Fact env_set_scons : forall n A (ϕ : fin n -> A) (i : fin n) (a b : A),
    a .: (ϕ <- b @ i) = ((a .: ϕ) <- b @ shift i).
Proof. 
  intros. unfold env_set. apply functional_extensionality. intros. destruct x.
  - simpl. destruct (fin_eqb i f ); auto.
  - reflexivity. 
Qed.

Fact env_set_scons_none : forall n A (ϕ : fin n -> A) (i : fin n) (a b : A),
    (a .: ϕ) <- b @ None = (b .: ϕ).
Proof. 
  intros. unfold env_set. apply functional_extensionality. intros. destruct x; auto.
Qed.

Fact env_set_idempotent : forall n A (l : fin n -> A) (i : fin n) (a b : A),
  (l <- a@i) <- b@i = (l <- b@i).
Proof. 
  intros. apply functional_extensionality. intros. unfold env_set.
  destruct (fin_eqb i x); auto.
Qed.

(* definitions and technical Facts about vector restrictions *)

Fact le_minus_plus n m : n <= m -> m = m - n + n. Proof. lia. Qed.
Fact le_succ_succ_diag_r m : m <= S (S m). Proof. lia. Qed.

Definition up_fin_until {n} m (H : n <= m) : ren n m. 
    intros fn. apply (shift_p (m - n)) in fn. 
    replace (m - n + n) with m in fn. apply fn. apply le_minus_plus. auto.
Defined.

Definition down_env_until' {A m} k (γ : fin (k + m) -> A) : fin m -> A := 
    ren_env γ (shift_p k).

(* down_env_until γ m H takes a vector γ and a proof that m is smaller than its size 
   and returns a new vector containing the last m elements of γ *)

Definition down_env_until {A n} (γ : fin n -> A) m (H : m <= n) : fin m -> A.
    replace (n) with ((n - m) + m) in γ. 2: {
        apply le_minus_plus in H. symmetry. auto.
    }
    eapply down_env_until'. apply γ.
Defined.

Fact up_fin_until_same n : forall Hn (fn : fin n),
    fn = up_fin_until n Hn fn.
Proof.
    intros. unfold up_fin_until. 
    remember (le_minus_plus n n Hn) as p. clear Heqp.
    revert p.
    assert (0 = n - n) as q by lia.
    destruct q. intro p. simpl in p.
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl). auto.
Qed.

Fact shift_p_s : forall n k (x : fin n), shift (shift_p k x) = shift_p (S k) x.
Proof. intros. simpl. auto. Qed.

Fact shift_cons_eq A n m (γ : fin n -> A) (fn : fin m) (p : m = n) (pS : S m = S n) q: 
    eq_rect_r (fun n0 => fin n0 -> A) γ p fn =
    eq_rect_r (fun n0 => fin n0 -> A) (q .: γ) pS (Some fn).
Proof.
    subst. rewrite (Eqdep_dec.UIP_dec Nat.eq_dec pS eq_refl). auto.
Qed.

(* adding new elements to a attr vector and then dropping them shouldnt change the result *)
Fact down_env_up A n (γ : fin n -> A) m (Hn : m <= n) (HSn : m <= S n) q :
    down_env_until γ m Hn = down_env_until (q .: γ) m HSn.
Proof.
    unfold down_env_until, down_env_until', ren_env. apply functional_extensionality.
    intros. 
    remember (eq_sym (le_minus_plus m n Hn)) as p. clear Heqp. 
    remember (eq_sym (le_minus_plus m (S n) HSn)) as pS. clear HeqpS.
    revert p. revert pS. 
    replace (S n - m) with (S (n - m)) by lia.
    rewrite <-shift_p_s. clear Hn. clear HSn.
    remember (shift_p (n - m) x) as fn. clear Heqfn.
    intros. apply shift_cons_eq.
Qed. 

Fact down_env_null A n (γ : fin n -> A) (H : 0 <= n): 
    null = down_env_until γ 0 H.
Proof.
    apply functional_extensionality. intros x. contradiction.
Qed.

(* a vector dropped to its own length is the original vector *)
Fact down_env_same A n (γ : fin n -> A) (H : n <= n): 
    γ = down_env_until γ n H.
Proof.
    unfold down_env_until, down_env_until', ren_env.
    apply functional_extensionality. intros x.
    remember (le_minus_plus n n H) as p. clear Heqp.
    revert p.
    assert (0 = n - n) as q by lia.
    destruct q. intro p.
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (eq_sym p) eq_refl). auto.
Qed.

Fact down_env_one A n (γ : fin (S n) -> A) (H : n <= S n): 
    ren_env γ shift = down_env_until γ n H.
Proof.
    unfold down_env_until, down_env_until', ren_env.
    apply functional_extensionality. intros x.
    remember (eq_sym (le_minus_plus n (S n) H)) as p. clear Heqp.
    revert p.
    assert (1 = S n - n) as q by lia.
    destruct q. intro p. simpl in *. auto.
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl). auto.
Qed.

Fact down_env_two A n (γ : fin (S (S n)) -> A) (H : n <= S (S n)): 
    ren_env (ren_env γ shift) shift = down_env_until γ n H.
Proof.
    unfold down_env_until, down_env_until', ren_env.
    apply functional_extensionality. intros x.
    remember (eq_sym (le_minus_plus n (S (S n)) H)) as p. clear Heqp.
    revert p.
    assert (2 = S (S n) - n) as q by lia.
    destruct q. intro p. simpl in *. 
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl). auto.
Qed.

Fact eq_rect_into_map A (n : nat) (γ : fin n -> A) (m : nat) (x : fin (n - m + m)) (p : n - m + m = n) :
  eq_rect_r (fun n0 => fin n0 -> A) γ p x = γ (eq_rect_r fin x (eq_sym p)).
Proof. revert γ x. destruct p. auto. Qed. 

Fact eq_rect_into_some (n m : nat) (x : fin n) (p : m = n) (pS : S m = S n):
  eq_rect_r fin (shift x) pS = shift (eq_rect_r fin x p).
Proof. 
    subst.
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec pS eq_refl).
    auto. 
Qed. 

Fact up_fin_until_s n m H Hs (f : fin n) :
    Some (up_fin_until m H f) = up_fin_until (S m) Hs f.
Proof.
    unfold up_fin_until. remember (le_minus_plus n m H) as p1. clear Heqp1.
    remember (le_minus_plus n (S m) Hs) as p2. clear Heqp2. 
    revert p1. revert p2. replace (S m - n) with (S (m - n)) by lia. 
    rewrite <-shift_p_s. intros. remember (shift_p (m - n) f) as i. clear Heqi.
    sfirstorder use: eq_rect_into_some.
Qed.

Fact shift_p_s_inner : forall n m k (x : fin n) (H : m = k + S n) (H' : m = S k + n), 
    eq_rect_r fin (shift_p k (shift x)) H = 
    eq_rect_r fin (shift_p (S k) x) H'.
Proof. 
    intros. subst. induction k.
    + simpl in *. rewrite (Eqdep_dec.UIP_dec Nat.eq_dec H' eq_refl). auto.
    + simpl in *. erewrite eq_rect_into_some with (x:=shift_p k (shift x)) (p:=eq_refl).
      erewrite IHk. clear IHk.
      replace (Some (Some (shift_p k x))) with (shift (shift (shift_p k x))) by auto.
      erewrite eq_rect_into_some with (x:=(shift (shift_p k x))) (pS:=H').
      f_equal. Unshelve. lia.
Qed.

Fact down_env_some A n (γ : fin n -> A) m (H : m <= n) (HSn : (S m) <= n) f :
    down_env_until γ (S m) HSn (shift f) = down_env_until γ m H f.
Proof.
    unfold down_env_until, down_env_until', ren_env.
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. f_equal.
    remember (eq_sym (eq_sym (le_minus_plus m n H))) as p. clear Heqp. 
    remember (eq_sym (eq_sym (le_minus_plus (S m) n HSn))) as pS. clear HeqpS.
    revert p. revert pS. 
    replace (n - m) with (S (n - S m)) by lia.
    remember (n - S m) as k. clear Heqk. 
    rewrite <-shift_p_s. 
    apply shift_p_s_inner.
Qed.

Fact down_unused_vector n m (H : m <= n): 
    unused_vector = down_env_until unused_vector m H.
Proof.
    unfold down_env_until, down_env_until', ren_env, unused_vector.
    apply functional_extensionality. intros x.
    rewrite eq_rect_into_map with (γ:=fun _ => Unused). auto. 
Qed.

Fact down_attrs_plus n (γ1 γ2 : attrs n) m (H : m <= n): 
    down_env_until γ1 m H γ+ down_env_until γ2 m H = down_env_until (γ1 γ+ γ2) m H.
Proof.
    unfold down_env_until, down_env_until', ren_env, attr_vector_add. 
    apply functional_extensionality. intros x. 
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. rewrite eq_rect_into_map. auto. 
Qed.

Fact down_attrs_lazify n (γ : attrs n) m (H : m <= n): 
    lazify_attrs (down_env_until γ m H) = down_env_until (lazify_attrs γ) m H.
Proof.
    unfold down_env_until, down_env_until', ren_env, lazify_attrs. 
    apply functional_extensionality. intros x. 
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. auto. 
Qed.

(* dropping a vector once to m and then again to a smaller size m' is the same as dropping it directly to m' *)
Fact down_env_twice A n (γ : fin n -> A) m m' (H : m <= n) (H' : m' <= n) (Hmm : m' <= m) :
    down_env_until (down_env_until γ m H) m' Hmm = down_env_until γ m' H'.
Proof.
    unfold down_env_until, down_env_until', ren_env. apply functional_extensionality. intros.
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. subst. rewrite eq_rect_into_map.
    f_equal.
    remember (eq_sym (eq_sym (le_minus_plus m n H))) as p1. clear Heqp1.
    remember (eq_sym (eq_sym (le_minus_plus m' n H'))) as p2. clear Heqp2.
    remember (eq_sym (eq_sym (le_minus_plus m' m Hmm))) as p3. clear Heqp3.
    remember (n - m) as m1. remember (m - m') as m2. revert p1. revert p2. revert p3. 
    replace (n - m') with (m1 + m2) by lia.
    clear H. clear H'. clear Hmm. clear Heqm1. clear Heqm2. clear γ.
    intros p3 p2. subst. 
    induction m2.
    - simpl in *. assert (m1 = m1 + 0) by lia. destruct H. intros.
      rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p1 eq_refl). auto.
    - replace (m1 + S m2) with (S (m1 + m2)) by lia. rewrite <-shift_p_s. rewrite <-shift_p_s.
      erewrite eq_rect_into_some with (x:=shift_p (m1 + m2) x) (p:=eq_refl).
      erewrite eq_rect_into_some with (x:=(shift_p m2 x)) (p:=eq_refl).
      remember (eq_rect_r fin (shift_p (m1 + m2) x) eq_refl) as fn. clear Heqfn.
      remember (eq_rect_r fin (shift_p m2 x) eq_refl) as fn2. clear Heqfn2.
      rewrite <-IHm2 with (p1:= eq_sym (Nat.add_assoc m1 m2 m')).
      remember (eq_sym (Nat.add_assoc m1 m2 m')) as p2. clear Heqp2. intros.
      clear IHm2. clear fn. clear x. 
      induction m1.
      + simpl in *. 
        rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p1 eq_refl). 
        rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p2 eq_refl). auto.
      + simpl in *. 
        replace (Some (shift_p m1 (shift fn2))) with (shift (shift_p m1 (shift fn2))) by auto.
        replace (Some (shift_p m1 fn2)) with (shift ((shift_p m1 fn2))) by auto.
        assert (S (m1 + m2 + m') = m1 + S (m2 + m')) by lia.
        rewrite eq_rect_into_some with (x:=(shift_p m1 (shift fn2))) (p:=H). f_equal.
        injection p2. intros.
        erewrite eq_rect_into_some with (x:= (shift_p m1 fn2)) (p:=H0).
        apply IHm1.
Qed.

(* if two vectors are the same dropped to a smaller size, then they are also equal dropped to an even smaller size *)
Fact down_env_smaller A n n' (γ : fin n -> A) (γ' : fin n' -> A) m (Hn : m <= n) (Hn' : m <= n') :
    down_env_until γ m Hn = down_env_until γ' m Hn' -> 
    forall m' (H : m' <= m) (H1 : m' <= n) (H2 : m' <= n'),
    down_env_until γ m' H1 = down_env_until γ' m' H2.
Proof.
    intros. 
    erewrite <-down_env_twice with (m:=m) (H:=Hn) (Hmm:=H0).
    erewrite <-down_env_twice with (m:=m) (H:=Hn') (Hmm:=H0).
    rewrite H. auto.
Qed.

Fact down_env_elem A n (γ : fin n -> A) m (Hn : m <= n) i :
    γ (up_fin_until n Hn i) = down_env_until γ m Hn i.
Proof.
    unfold up_fin_until, down_env_until, down_env_until', ren_env. 
    rewrite eq_rect_into_map. f_equal. 
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (eq_sym (eq_sym (le_minus_plus m n Hn))) (le_minus_plus m n Hn)). auto. 
Qed.

Fact down_attrs_le n (γ1 γ2 : attrs n) m (H : m <= n): 
    γ1 γ<= γ2 -> down_env_until γ1 m H γ<= down_env_until γ2 m H.
Proof.
    unfold down_env_until, down_env_until', ren_env, attr_vector_le. intros.
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. auto. 
Qed.

Fact down_attrs_stricter n (γ1 γ2 : attrs n) m (H : m <= n): 
    γ1 γS<= γ2 -> down_env_until γ1 m H γS<= down_env_until γ2 m H.
Proof.
    unfold down_env_until, down_env_until', ren_env, attr_vector_stricter. intros.
    rewrite eq_rect_into_map. rewrite eq_rect_into_map. auto. 
Qed.


Lemma down_env_until_uip n (γ : attrs n) m (H1 H2 : m <= n) :
  down_env_until γ m H1 = down_env_until γ m H2.
Proof.
  unfold down_env_until, down_env_until'. 
  remember (eq_sym (le_minus_plus m n H1)) as p1. clear Heqp1.
  remember (eq_sym (le_minus_plus m n H2)) as p2. clear Heqp2.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p1 p2). auto.
Qed.

Fact eq_rect_into_map_refl A (n: nat) (γ : fin n -> A) (x : fin n) :
  eq_rect_r (fun n0 => fin n0 -> A) γ eq_refl x = γ (eq_rect_r fin x (eq_sym eq_refl)).
Proof. revert γ x. auto. Qed. 

Fact eq_rect_into_map_s A k m (γ : fin (k + S m) -> A) (x : fin m) (p : S (k + m) = k + S m) :
  eq_rect_r (fun n0 => fin n0 -> A) γ p (Some (shift_p k x)) = 
  γ (eq_rect_r fin (shift (shift_p k x)) (eq_sym p)).
Proof. revert γ x. rewrite <-p. auto. Qed. 
    
Definition pad_with' {n} (q : attr) (γ : attrs n) k : attrs (k + n).
  induction k. simpl. apply γ.
  replace (S k + n) with (S (k + n)) by auto. intros i. destruct i.
  apply IHk. apply f. apply q.
Defined.

Definition pad_with {n} (q : attr) (γ : attrs n) m (H : n <= m) : attrs m. 
  remember (pad_with' q γ (m - n)) as γPad. clear HeqγPad.
  replace (m - n + n) with m in γPad. apply γPad.
  apply le_minus_plus. auto.
Defined.

Lemma pad_with_same n q (γ : attrs n) (H : n <= n) :
  γ = pad_with q γ n H.
Proof.
    unfold pad_with. remember (le_minus_plus n n H) as p. clear Heqp.
    revert p. replace (n - n) with 0 by lia. intros. simpl in *. 
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl). auto.
Qed.

Lemma pad_with_s n m q (H : n <= m) Hs (γ: attrs n) :
    q .: (pad_with q γ m H) = pad_with q γ (S m) Hs.
Proof.
    unfold pad_with. intros. apply functional_extensionality. intros.
    remember (le_minus_plus n m H) as p1. clear Heqp1.
    remember (le_minus_plus n (S m) Hs) as p2. clear Heqp2.
    revert p2. replace (S m - n) with (S (m - n)) by lia. 
    remember (m - n) as k. clear Heqk. intros. subst. clear H. clear Hs.
    destruct x; simpl.
    - induction k; simpl in *; rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p2 eq_refl); auto.
    - rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p2 eq_refl); auto.
Qed.

Lemma pad_with_null n : forall q (i : fin n) H, 
    pad_with q null n H i = q.
Proof.
    intros. induction n. contradiction.
    erewrite <-pad_with_s. destruct i; simpl; auto.
    Unshelve. lia.
Qed.

Lemma pad_with_scons n m q (H : n <= m) Hs (γ1 : attrs n) γ2 :
  γ2 = pad_with q γ1 m H ->
  q .: γ2 = pad_with q γ1 (S m) Hs.
Proof.
    intros. erewrite <-pad_with_s. f_equal. eauto.
Qed.

Fixpoint fin_to_nat {n} (f : fin (S n)) : nat. 
    destruct f. destruct n. contradiction. apply S. eapply fin_to_nat. eapply f. apply 0.
Defined.

Lemma fin_to_nat_s : forall n (f : fin (S n)), 
    fin_to_nat (shift f) = S (fin_to_nat f).
Proof. intros. unfold fin_to_nat, shift. simpl. f_equal. Qed.

Lemma fin_to_nat_none : forall n, 
    @fin_to_nat n None = 0.
Proof. sauto lq: on. Qed.

Lemma fin_to_nat_bounded : forall n (i : fin (S n)), 
    S n > fin_to_nat i.
Proof.
    intros. induction n. 
    - destruct i; try contradiction. simpl. auto.
    - destruct i; simpl; try lia. specialize (IHn f). lia.
Qed.

Lemma q_in_padded n m q (γ : attrs (S m)) Hs i:
    fin_to_nat i + S m < S n -> 
    pad_with q γ (S n) Hs i = q.
Proof.
    intros. generalize dependent m. induction n; intros.
    - assert (m = 0) by lia. subst. destruct i. contradiction.
      rewrite fin_to_nat_none in H. lia.
    - assert (S m <= S n) by lia. erewrite <-pad_with_s. Unshelve. all: try auto. 
      destruct i; simpl; auto. 
      eapply IHn. replace (Some f) with (shift f) in H by auto.
      rewrite fin_to_nat_s in H. lia.
Qed.

Lemma ltb_up_from m n (H : S m <= S n) (i : fin (S n)) :
    S n <= fin_to_nat i + S m ->
    exists (j : fin (S m)), i = up_fin_until (S n) H j.
Proof.
    intros. generalize dependent m. induction n; intros.
    - assert (m = 0) by lia. subst. exists None. destruct i. contradiction.
      unfold up_fin_until. simpl. 
      remember (le_minus_plus 1 1 H) as p. clear Heqp.
      revert p. simpl. intros.
      rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl); auto.
    - destruct m. 
        + exists None. remember (fin_to_nat_bounded (S n) i). clear Heqg.
          assert (S n = fin_to_nat i) by lia. destruct i.
          * assert (S 0 <= S n) by lia.
            specialize (IHn f 0 H2). edestruct IHn.
            replace (Some f) with (shift f) in H1 by auto.
            rewrite fin_to_nat_s in H1. lia.
            subst. erewrite up_fin_until_s. destruct x; eauto. contradiction.
          * rewrite fin_to_nat_none in H1. congruence.    
        + destruct i.
          * destruct (S (S m) <=? S n) eqn:h. 
            ** rewrite Nat.leb_le in h.
               replace (Some f) with (shift f) in H0 by auto. 
               rewrite fin_to_nat_s in H0.
               specialize (IHn f (S m) h). edestruct IHn. lia.
               exists x. subst. erewrite up_fin_until_s. eauto.
            ** rewrite Nat.leb_gt in h. assert (m = n) by lia. subst. clear h. 
               exists (shift f). rewrite <-up_fin_until_same. auto.
          * rewrite fin_to_nat_none in H0. assert (m = n) by lia. 
            exists None. subst. rewrite <-up_fin_until_same. auto.
Qed.

(* consider two vectors γ1 and γ2 and some index m, such that:
   1) γ1 is Strict at every index prior to m 
   2) γ1 is less than γ2 at every index after m (inclusive)
       + this means at any index after m, if γ2 is nonzero then γ1 is also nonzero
   Then it is the case that if γ2 is nonzero at some index i, γ1 is nonzero at the same index.
   
   This is true by case analysis. If i lands before the suffix m, then 
   γ1 i is nonzero by condition 1. If i lands after the suffix m, then γ1 i is known to be 
   less than γ2 i, so if γ2 i is nonzero, γ1 i must also be. *)
Lemma pad_after_down_nonone {n} q (γ1 γ2 : attrs n) m (H : m <= n) i :
  γ1 = pad_with q (down_env_until γ1 m H) n H ->
  down_env_until γ1 m H γ<= down_env_until γ2 m H ->
  q <> Strict ->
  γ2 i <> Strict ->
  γ1 i <> Strict.
Proof with (eauto).
    intros. rewrite H0. unfold attr_vector_le in H1.
    destruct n; try contradiction. destruct m. rewrite <-down_env_null. rewrite pad_with_null. congruence.
    remember (fin_to_nat i) as iNat. 
    destruct (Nat.ltb (iNat + (S m)) (S n)) eqn:h.
    (* i + m < n, so i is not in the last m elements of the vector *)
    - rewrite Nat.ltb_lt in h. subst. rewrite q_in_padded; auto. 
    (* i + m >= n, so i is in the last m elements of the vector *)
    - rewrite Nat.ltb_ge in h. subst. 
      eapply ltb_up_from with (H:=H) in h. 
      destruct h as [j hj]. subst. specialize (H1 j). repeat rewrite <-down_env_elem in H1.
      rewrite <-H0. 
      apply attr_le_nonstrict in H1; auto. 
Qed.

Lemma pad_after_down_nonzero {n} q (γ1 γ2 : attrs n) m (H : m <= n) i :
  γ1 = pad_with q (down_env_until γ1 m H) n H ->
  down_env_until γ1 m H γS<= down_env_until γ2 m H ->
  q <> Lazy ->
  q <> Unused ->
  γ2 i <> Lazy ->
  γ2 i <> Unused ->
  γ1 i <> Lazy /\ γ1 i <> Unused.
Proof with (eauto).
    intros. rewrite H0. unfold attr_vector_le in H1.
    destruct n; try contradiction. destruct m. rewrite <-down_env_null. rewrite pad_with_null. split; congruence.
    remember (fin_to_nat i) as iNat. 
    destruct (Nat.ltb (iNat + (S m)) (S n)) eqn:h.
    (* i + m < n, so i is not in the last m elements of the vector *)
    - rewrite Nat.ltb_lt in h. subst. rewrite q_in_padded; auto. 
    (* i + m >= n, so i is in the last m elements of the vector *)
    - rewrite Nat.ltb_ge in h. subst. 
      eapply ltb_up_from with (H:=H) in h. 
      destruct h as [j hj]. subst. specialize (H1 j). repeat rewrite <-down_env_elem in H1.
      rewrite <-H0. 
      apply attr_stricter_nonlazy in H1; auto. 
Qed. 

Lemma pad_with'_s n k q (γ : attrs n) :
  pad_with' q γ (S k) = q .: pad_with' q γ k.
Proof.
  intros. apply functional_extensionality. intros.
  destruct x; simpl; auto.
Qed.

Lemma pad_with_unused_vector n' n'' : forall H, 
    pad_with Unused (@unused_vector n') n'' H = unused_vector.
Proof.
    intros. unfold unused_vector, pad_with.
    apply functional_extensionality. intros.
    remember (le_minus_plus n' n'' H) as p. clear Heqp. 
    revert p. remember (n'' - n') as k. generalize dependent n'.
    induction k; intros. 
    - assert (n'' = n') by lia. subst. simpl in *; auto.
    - rewrite pad_with'_s. subst. 
      rewrite eq_rect_into_map_refl with (γ:= (Unused .: pad_with' Unused (fun _ : fin n' => Unused) k)).
      remember (eq_sym eq_refl) as p. clear Heqp. 
      rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl); auto. 
      destruct x; simpl; auto. clear p. clear IHk. clear H. clear Heqk. 
      induction k; simpl. auto.
      destruct f; auto.
Qed.

Lemma down_pad_inv : forall n n' a (γ : fin n' -> attr) H, 
    γ = down_env_until (pad_with a γ n H) n' H.
Proof.
    intros.
    unfold down_env_until, pad_with. 
    remember (le_minus_plus n' n H) as p. clear Heqp.
    remember (eq_sym p) as p1. clear Heqp1.
    remember (n - n') as k. clear Heqk.
    revert p. rewrite <-p1. intros.
    rewrite (Eqdep_dec.UIP_dec Nat.eq_dec p eq_refl). clear p. clear p1. clear H.
    induction k; auto. 
Qed.

#[export]Hint Unfold
  attr_eqb attr_le attr_add unused_vector strictvector 
  attr_vector_add attr_vector_le env_set
  : attributes.

#[export]Hint Resolve
  attr_eqb_true attr_eqb_eq attr_eqb_neq pad_with_scons pad_with_same
  cadd_zero_ident_r cadd_zero_ident_l cadd_and cadd_idem down_env_until_uip
  cvec_add_zeroes_ident_r cvec_add_zeroes_ident_l cvec_add_zeroes_both cvec_add_idem
  env_set_diff_index env_set_scons env_set_scons_none env_set_idempotent unused_vector_cons
  down_attrs_le down_env_elem down_env_twice down_attrs_plus down_unused_vector down_env_some
  up_fin_until_s down_env_two down_env_one down_env_same down_env_up attr_vector_le_sum_distrib_l
  attr_vector_le_sum_distrib_r attr_vector_le_refl
  : attributes.
#[export]Hint Rewrite
  attr_eqb_true attr_eqb_eq attr_eqb_neq pad_with_scons pad_with_same
  cadd_zero_ident_r cadd_zero_ident_l cadd_and cadd_idem down_env_until_uip
  cvec_add_zeroes_ident_r cvec_add_zeroes_ident_l cvec_add_zeroes_both cvec_add_idem
  env_set_diff_index env_set_scons env_set_scons_none env_set_idempotent unused_vector_cons
  down_attrs_le down_env_elem down_env_twice down_attrs_plus down_unused_vector down_env_some
  up_fin_until_s down_env_two down_env_one down_env_same down_env_up attr_vector_le_sum_distrib_l
  attr_vector_le_sum_distrib_r
  : attributes.