Require Export strictness.absence.cbn.syntax.
Require Export strictness.absence.cbpv.typing.
From Coq Require Import FunctionalExtensionality.

Definition cbnContext n : Type := fin n -> CbnTy n * attrs n.

Definition cbnContext_insert {n} (T : CbnTy n) (γ : attrs n) (Γ : cbnContext n) : cbnContext (S n) := 
    (Unused T↑ T, Unused .: γ) .: (fun fn => let '(τ, γ) := Γ fn in (Unused T↑ τ, Unused .: γ)).

Fixpoint attrs_in_type {n} (T : CbnTy n) := 
  match T with 
  | TUnit => unused_vector
  | TProd γ1 T1 γ2 T2 => γ1 γ+ γ2 γ+ attrs_in_type T1 γ+ attrs_in_type T2
  | TSum γ1 T1 γ2 T2 => γ1 γ+ γ2 γ+ attrs_in_type T1 γ+ attrs_in_type T2
  | TArrow γInput q' γ T1 T2 => γ γ+ attrs_in_type T1 γ+ (γ↓ (attrs_in_type T2))
  end.

Lemma attrs_in_type_map n m (ξ : attrs n -> attrs m) (T : CbnTy n) : 
  ξ unused_vector = unused_vector ->
  (forall γ1 γ2, ξ (γ1 γ+ γ2) = ξ γ1 γ+ ξ γ2) ->
  attrs_in_type (map_cbnTy ξ T) = ξ (attrs_in_type T).
Proof with (eauto).
  generalize dependent m.
  induction T; simpl in *; intros... 
  - repeat rewrite <-cvec_add_assoc.
    erewrite IHT1... erewrite IHT2...
    repeat erewrite H0...
  - repeat rewrite <-cvec_add_assoc.
    erewrite IHT1... erewrite IHT2...
    repeat erewrite H0...
  - erewrite IHT1... 
    repeat erewrite H0...
    erewrite IHT2... 
    unfold up_map. apply functional_extensionality. intros j.
    destruct j...
    unfold ren_env, unused_vector in *...
    rewrite H...
  + intros. unfold up_map. apply functional_extensionality. intros j.
    destruct j...     
    unfold ren_env, attr_vector_add in *. 
    rewrite H0...
Qed.

Lemma attrs_in_type_up n (T : CbnTy n) :  
  attrs_in_type (Unused T↑ T) = Unused .: attrs_in_type T.
Proof.
  apply attrs_in_type_map.
  rewrite <-unused_vector_cons. auto.
  intros. rewrite <-cvec_add_cons. rewrite cadd_idem. auto.
Qed.

Lemma attrs_in_type_ren n m (ξ : ren m n) (T : CbnTy n) : 
  attrs_in_type (ren_cbnTy ξ T) = ren_env (attrs_in_type T) ξ.
Proof with (eauto).
  generalize dependent m.
  induction T; simpl in *; intros... 
  - repeat rewrite <-cvec_add_assoc.
    erewrite IHT1... erewrite IHT2...
  - repeat rewrite <-cvec_add_assoc.
    erewrite IHT1... erewrite IHT2...
  - erewrite IHT1... 
    erewrite IHT2... 
Qed.

Lemma attrs_in_type_down n (T : CbnTy (S n)) : 
  attrs_in_type (down_cbnTy T) = γ↓ (attrs_in_type T).
Proof with (eauto).
  apply attrs_in_type_ren.
Qed.

Fixpoint ty_wf {n} (τ : CbnTy n) :=
  match τ with 
  | TUnit => True
  | TSum γ1' T1 γ2' T2 => 
      lazify_attrs γ1' = lazify_attrs γ1' γ+ lazify_attrs (attrs_in_type T1) /\
      lazify_attrs γ2' = lazify_attrs γ2' γ+ lazify_attrs (attrs_in_type T2) /\
      ty_wf T1 /\ ty_wf T2 
  | TProd γ1' T1 γ2' T2 =>
      lazify_attrs γ1' = lazify_attrs γ1' γ+ lazify_attrs (attrs_in_type T1) /\
      lazify_attrs γ2' = lazify_attrs γ2' γ+ lazify_attrs (attrs_in_type T2) /\
      ty_wf T1 /\ ty_wf T2 
  | TArrow γInput q γ T1 T2 =>
      lazify_attrs γInput = lazify_attrs γInput γ+ lazify_attrs (attrs_in_type T1) /\
      lazify_attrs γ = lazify_attrs γ γ+ lazify_attrs (γ↓ (attrs_in_type T2)) /\
      ty_wf T1 /\ ty_wf T2 
  end.

Lemma ty_wf_map n m (ξ : attrs n -> attrs m) (T : CbnTy n) : 
  ξ unused_vector = unused_vector ->
  (forall γ1 γ2, ξ (γ1 γ+ γ2) = ξ γ1 γ+ ξ γ2) ->
  (forall γ, ξ (lazify_attrs γ) = lazify_attrs (ξ γ)) ->
  ty_wf T -> ty_wf (map_cbnTy ξ T).
Proof with (eauto).
  generalize dependent m.
  induction T; simpl in *; intros... 
  - destruct H2, H3, H4.
    eapply IHT1 in H4...
    eapply IHT2 in H5... repeat split...
    all: erewrite attrs_in_type_map...
    all: repeat erewrite <-H1...
    all: repeat erewrite <-H0...
    all: f_equal...
  - destruct H2, H3, H4.
    eapply IHT1 in H4...
    eapply IHT2 in H5... repeat split...
    all: erewrite attrs_in_type_map...
    all: repeat erewrite <-H1...
    all: repeat erewrite <-H0...
    all: f_equal...
  - destruct H2, H3, H4.
    eapply IHT1 in H4...
    assert (up_map ξ unused_vector = unused_vector). { 
      unfold up_map, unused_vector, ren_env. apply functional_extensionality. intros x.
      destruct x; auto. eapply equal_f in H. erewrite H... 
    }
    assert (forall γ1 γ2 : attrs (S n), up_map ξ (γ1 γ+ γ2) = up_map ξ γ1 γ+ up_map ξ γ2). {
      intros. unfold up_map. apply functional_extensionality. intros j.
      destruct j...     
      unfold ren_env, attr_vector_add in *. 
      rewrite H0...
    }
    assert (forall γ : attrs (S n), up_map ξ (lazify_attrs γ) = lazify_attrs (up_map ξ γ)). {
      intros. unfold up_map. apply functional_extensionality. intros j.
      destruct j...   
      unfold ren_env, lazify_attrs in *.   
      rewrite H1...
    }
    eapply IHT2 with (ξ:=up_map ξ) in H5...
    repeat split...
    all: erewrite attrs_in_type_map...
    + repeat erewrite <-H1...
      repeat erewrite <-H0... f_equal...
    + replace (γ↓ up_map ξ (attrs_in_type T2)) with 
        (ξ (γ↓ attrs_in_type T2)).
      repeat erewrite <-H1...
      repeat erewrite <-H0... f_equal...
      unfold down_attrs, up_map, ren_env. apply functional_extensionality. intros x. simpl...
Qed.

Lemma ty_wf_up n (T : CbnTy n) :  
  ty_wf T -> ty_wf (Unused T↑ T).
Proof.
  apply ty_wf_map.
  rewrite <-unused_vector_cons. auto.
  intros. rewrite <-cvec_add_cons. rewrite cadd_idem. auto.
  intros. rewrite lazify_cons. auto.
Qed.

Lemma ty_wf_ren n m (ξ : ren m n) (T : CbnTy n) : 
  ty_wf T -> ty_wf (ren_cbnTy ξ T).
Proof with (eauto).
  generalize dependent m.
  induction T; simpl in *; intros... 
  - destruct H, H0, H1.
    repeat erewrite attrs_in_type_ren. 
    repeat split...
    all: repeat rewrite lazify_attrs_ren. 
    all: apply cvec_add_ren...
  - destruct H, H0, H1.
    repeat erewrite attrs_in_type_ren. 
    repeat split...
    all: repeat rewrite lazify_attrs_ren. 
    all: apply cvec_add_ren...
  - destruct H, H0, H1.
    repeat erewrite attrs_in_type_ren.
    unfold down_attrs in *.  
    repeat split... 
    all: repeat rewrite lazify_attrs_ren. 
    apply cvec_add_ren...
    rewrite lazify_attrs_ren in H0.
    replace (ren_env (ren_env (lazify_attrs (attrs_in_type T2)) (up_ren (m:=m) (n:=n) ξ)) shift) with 
    (ren_env (ren_env (lazify_attrs (attrs_in_type T2)) shift) ξ)...
    apply cvec_add_ren...
Qed.

Lemma ty_wf_down n (T : CbnTy (S n)) : 
  ty_wf T -> ty_wf (down_cbnTy T).
Proof with (eauto).
  apply ty_wf_ren.
Qed.

Definition ty_wf_gamma {n} (γ : attrs n) (T : CbnTy n) :=
  ty_wf T /\ lazify_attrs γ = lazify_attrs γ γ+ lazify_attrs (attrs_in_type T).

Inductive cbnWt {n} (γ : attrs n) (Γ : cbnContext n) : Term n -> CbnTy n -> Prop :=
  | CBN_T_Var i A γ' :
    (A, γ') = Γ i ->
    γ = (γ' <- Strict @ i) ->
(* ----------------------------------- *)
    cbnWt γ Γ (tVar i) A

  | CBN_T_Unit :
    γ = unused_vector ->
(* --------------------- *)
    cbnWt γ Γ tUnit TUnit 

  | CBN_T_Let q γ1 γ2 t1 t2 T1 T2 T :
    cbnWt γ1 Γ t1 T1 ->
    cbnWt (q .: γ2) (cbnContext_insert T1 γ1 Γ) t2 T2 -> 
    T = down_cbnTy T2 ->
    γ = lazify_attrs γ1 γ+ γ2 ->
(* --------------------- *)
    cbnWt γ Γ (tLet t1 t2) T

  | CBN_T_Pair γ1 γ2 t1 t2 T1 T2 :
    cbnWt γ1 Γ t1 T1 ->
    cbnWt γ2 Γ t2 T2 ->
    γ = lazify_attrs (γ1 γ+ γ2) ->
(* ----------------------------------- *)
    cbnWt γ Γ (tPair t1 t2) (TProd γ1 T1 γ2 T2)

  | CBN_T_Inl γ' γ'' t1 T1 T2 :
    cbnWt γ' Γ t1 T1 ->
    γ = lazify_attrs (γ' γ+ γ'' γ+ attrs_in_type T2) ->
    lazify_attrs γ' = lazify_attrs γ'' ->
    ty_wf_gamma γ'' T2 ->
(* ----------------------------------- *)
    cbnWt γ Γ (tInl t1) (TSum γ' T1 γ'' T2)

  | CBN_T_Inr γ' γ'' t2 T1 T2 :
    cbnWt γ' Γ t2 T2 ->
    γ = lazify_attrs (γ' γ+ γ'' γ+ attrs_in_type T1) ->
    lazify_attrs γ' = lazify_attrs γ'' ->
    ty_wf_gamma γ''  T1 ->
(* ----------------------------------- *)
    cbnWt γ Γ (tInr t2) (TSum γ'' T1 γ' T2)

  | CBN_T_Seq t1 t2 T γ1 γ2 :
    cbnWt γ1 Γ t1 TUnit ->
    cbnWt γ2 Γ t2 T ->
    γ = γ1 γ+ γ2 ->
(* ----------------------------------- *)
    cbnWt γ Γ (tSeq t1 t2) T

  | CBN_T_Split t1 t2 q1 q2 γ1 γ2 γ1' γ2' T1 T2 T T':
    cbnWt γ1 Γ t1 (TProd γ1' T1 γ2' T2) ->
    cbnWt (q1 .: (q2 .: γ2)) 
      (cbnContext_insert (Unused T↑ T1) (Unused .: γ1') (cbnContext_insert T2 γ2' Γ)) t2 T' ->
    γ = γ1 γ+ γ2 ->
    T = down_cbnTy (down_cbnTy T') ->
(* ----------------------------------- *)
    cbnWt γ Γ (tSplit t1 t2) T

  | CBN_T_Case t1 t2 t3 q1 q2 γ1 γ2 γ1' γ2' TL1 TR1 T T2 T3:
    cbnWt γ1 Γ t1 (TSum γ1' TL1 γ2' TR1) ->
    cbnWt (q1 .: γ2) (cbnContext_insert TL1 γ1' Γ) t2 T2 ->
    cbnWt (q2 .: γ2) (cbnContext_insert TR1 γ2' Γ) t3 T3 ->
    γ = γ1 γ+ γ2 γ+ lazify_attrs γ1' γ+ lazify_attrs γ2' ->
    T = down_cbnTy T2 ->
    T = down_cbnTy T3 ->
(* ----------------------------------- *)
    cbnWt γ Γ (tCase t1 t2 t3) T

  | CBN_T_Abs q γInput γ' t T1 T2 :
    cbnWt (q .: γ') (cbnContext_insert T1 γInput Γ) t T2 ->
    lazify_attrs (γ↓ attrs_in_type T2) = lazify_attrs (γ↓ attrs_in_type T2) γ+ lazify_attrs γInput ->
    ty_wf_gamma γInput T1 ->
    γ = lazify_attrs γ' γ+ lazify_attrs γInput ->
(* ----------------------------------- *)
    cbnWt γ Γ (tAbs t) (TArrow γInput q γ' T1 T2)

  | CBN_T_App t1 t2 q γ1 γInput γ3 T1 T2 T2' :
    cbnWt γ1 Γ t1 (TArrow γInput q γ3 T1 T2') -> 
    cbnWt γInput Γ t2 T1 ->
    γ = γ1 γ+ γ3 γ+ lazify_attrs γInput ->
    T2 = down_cbnTy T2' ->
(* ----------------------------------- *)
    cbnWt γ Γ (tApp t1 t2) T2

  | CBN_T_Sub γ' t T :
    cbnWt γ' Γ t T -> 
    γ γ<= γ' ->
(* ----------------------------------- *)
    cbnWt γ Γ (tSub t) T
.

Hint Constructors cbnWt : cbnTyping.