Require Export strictness.absence.cbn.typing.
Require Export strictness.absence.cbpv.renaming.
Require Export strictness.absence.cbpv.soundness. 
From Hammer Require Import Tactics.
Require Import Coq.Program.Equality.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.
 
Fixpoint translateType {n} (T : CbnTy n) : CompTy n * attrs n :=
    match T with
    | TUnit => (CF VUnit, unused_vector)
    | TSum γ1' T1 γ2' T2 =>
        let '(A1, γ1) := translateType T1 in 
        let '(A2, γ2) := translateType T2 in 
        (CF (VSum (VThunk (γ1' γ+ γ1) A1) (VThunk (γ2' γ+ γ2) A2)), 
        lazify_attrs (γ1 γ+ γ2 γ+ γ1' γ+ γ2'))
    | TProd γ1' T1 γ2' T2 =>
        let '(A1, γ1) := translateType T1 in 
        let '(A2, γ2) := translateType T2 in 
        (CF (VProd (VThunk (γ1' γ+ γ1) A1) (VThunk (γ2' γ+ γ2) A2)), 
        lazify_attrs (γ1 γ+ γ2 γ+ γ1' γ+ γ2'))
    | TArrow γInput q γ T1 T2 =>
        let '(A, γ1') := translateType T1 in 
        let '(B, γ2') := translateType T2 in 
        (CAbs (q C+ γ2' None) (VThunk (γInput γ+ γ1') A) (down_ty B), γ γ+ (γ↓ γ2') γ+ lazify_attrs γ1')
    end.

Lemma down_map_up n m k (ξ : attrs n -> attrs m) (T : Ty (S n) k) :
  map_Ty ξ (down_ty T) = down_ty (map_Ty (up_map ξ) T).
Proof with (eauto).
  induction T; intros; unfold down_ty; simpl; f_equal...
Qed.

Lemma translateTypeMap {n m} (ξ : attrs n -> attrs m) (T : CbnTy n) B γ:
    (B, γ) = translateType T ->
    ξ unused_vector = unused_vector ->
    (forall γ1 γ2, ξ (γ1 γ+ γ2) = ξ γ1 γ+ ξ γ2) ->
    (forall γ, ξ (lazify_attrs γ) = lazify_attrs (ξ γ)) ->
    (map_Ty ξ B, ξ γ) = translateType (map_cbnTy ξ T).
Proof with (eauto with attributes).
    intros. generalize dependent m. generalize dependent B. generalize dependent γ. 
    induction T; intros; simpl in *.
    - sinvert H. repeat f_equal... 
    - destruct (translateType T1), (translateType T2). sinvert H. simpl. 
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal...
      repeat rewrite lazify_attrs_add. 
      repeat erewrite H1...
      repeat erewrite H2...
    - destruct (translateType T1), (translateType T2). sinvert H. simpl.    
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal...
      repeat rewrite lazify_attrs_add. 
      repeat erewrite H1...
      repeat erewrite H2...
    - destruct (translateType T1), (translateType T2). sinvert H. simpl.
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal...
      + apply down_map_up.
      + repeat rewrite H1. repeat rewrite H2. f_equal.
      + unfold up_map. apply functional_extensionality. intros j.
        destruct j...
        unfold ren_env, unused_vector in *...
        rewrite H0...
      + intros. unfold up_map. apply functional_extensionality. intros j.
        destruct j...     
        unfold ren_env, attr_vector_add in *. 
        rewrite H1...
      + intros. unfold up_map. apply functional_extensionality. intros j.
        destruct j...   
        unfold ren_env, lazify_attrs in *.   
        rewrite H2...
Qed.

Lemma translateTypeUp {n} (T : CbnTy n) B γ:
    (B, γ) = translateType T ->
    (up_Ty Unused B, Unused .: γ) = translateType (Unused T↑ T).
Proof with (eauto with attributes).
    unfold up_Ty, up_cbnTy. intros.
    eapply translateTypeMap...
    intros. rewrite <-cvec_add_cons. simpl...
    intros. rewrite lazify_cons. simpl...
Qed.

Lemma down_ren_up n m k (ξ : ren m n) (T : Ty (S n) k) :
  ren_ty ξ (down_ty T) = down_ty (ren_ty (up_ren ξ) T).
Proof with (eauto).
  induction T; intros; unfold down_ty; simpl; f_equal...
Qed.

Lemma translateTypeRen {n m} (T : CbnTy n) (ξ : ren m n) B γ :
    (B, γ) = translateType T ->
    translateType (ren_cbnTy ξ T) = (ren_ty ξ B, ren_env γ ξ).
Proof with (eauto with attributes).
    intros. 
    generalize dependent m. generalize dependent B. generalize dependent γ. 
    dependent induction T; simpl in *; intros.
    - sinvert H. f_equal...
    - destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. sinvert H. simpl in *.
      erewrite IHT1... erewrite IHT2... f_equal.
    - destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. sinvert H. simpl in *.
      erewrite IHT1... erewrite IHT2... f_equal.
    - destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. sinvert H. simpl in *.
      erewrite IHT1... erewrite IHT2... repeat f_equal. symmetry. apply down_ren_up.
Qed.

Lemma translateTypeDownOne {n} (T : CbnTy (S n)) m (H : m <= n) B γ :
    (B, γ) = translateType T ->
    translateType (down_cbnTy T) = (down_ty B, down_attrs γ).
Proof with (eauto with attributes).
  intros. apply translateTypeRen...
Qed.

Lemma translateTypeDownTwo {n} (T : CbnTy (S (S n))) m (H : m <= n) B γ :
    (B, γ) = translateType T ->
    translateType (down_cbnTy (down_cbnTy T)) = (down_ty (down_ty B), down_attrs (down_attrs γ)).
Proof with (eauto with attributes).
    intros. 
    erewrite translateTypeDownOne... erewrite translateTypeDownOne...
Qed.

Definition translateContext {n} (Γ : cbnContext n) : context n :=
    fun (i : fin n) => 
        let '(τ, γ) := (Γ i) in 
        let '(B, γ') := translateType τ in 
        VThunk (γ γ+ γ') B.

Lemma contextTransReverse : forall n (Γ : cbnContext n) (i : fin n) γ γ' B T,
    (T, γ) = Γ i -> 
    (B, γ') = translateType T -> 
    VThunk (γ γ+ γ') B = (translateContext Γ) i.
Proof. 
    intros. unfold translateContext. 
    destruct (Γ i). sinvert H. destruct (translateType c). sinvert H0. auto.
Qed.

Lemma contextTranslationHom : forall n (Γ : cbnContext n) γ γ' B T,
    (B, γ') = translateType T -> 
    translateContext (cbnContext_insert T γ Γ) = 
    ctx_insert (VThunk (γ γ+ γ') B) (translateContext Γ).
Proof with eauto.
    intros. unfold translateContext, cbnContext_insert, ctx_insert. 
    destruct (translateType T) eqn:h. sinvert H.
    apply functional_extensionality.
    intros. destruct x; simpl; f_equal.
    - destruct (Γ f); simpl. unfold up_valTy. 
      destruct (translateType c0) eqn:h2. 
      simpl. erewrite <-translateTypeUp... f_equal... rewrite <-cvec_add_cons...
    - unfold up_valTy. simpl. 
      erewrite <-translateTypeUp... f_equal... rewrite <-cvec_add_cons...
Qed.

Fixpoint translateTerm {n} (e : Term n) : Comp n :=
    match e with
    | tVar i => cForce (vVar i)
    | tAbs e => cAbs (translateTerm e)
    | tApp e1 e2 =>
        cApp (translateTerm e1) (vThunk (translateTerm e2))
    | tLet t1 t2 => 
        cLet (cRet (vThunk (translateTerm t1))) (translateTerm t2)
    | tUnit => cRet vUnit
    | tSeq e1 e2 =>
        cLet
            (translateTerm e1)
            (cSeq (vVar var_zero) ((ren_Comp shift) (translateTerm e2)))
    | tPair e1 e2 =>
        cRet (vPair (vThunk (translateTerm e1)) (vThunk (translateTerm e2)))
    | tInl e => cRet (vInl (vThunk (translateTerm e)))
    | tInr e => cRet (vInr (vThunk (translateTerm e)))
    | tSplit e1 e2 =>
        cLet 
            (translateTerm e1) 
            (cSplit 
                (vVar var_zero) 
                ((ren_Comp up2_ren') (translateTerm e2)))
    | tCase e e1 e2 =>
        cLet (translateTerm e)
            (cCase (vVar var_zero)
                ((ren_Comp up_ren') (translateTerm e1))
                ((ren_Comp up_ren') (translateTerm e2)))
    | tSub e => cSub (translateTerm e)
    end.

Create HintDb trans.
#[export] Hint Resolve translateType
    translateTerm contextTransReverse
    contextTranslationHom : trans.
#[export] Hint Rewrite contextTransReverse
    contextTranslationHom : trans.

(* 
  contexts for checking CBN terms must obey an invariant: 
    the vectors associated with variables must already contain 
    any uses that appears in the types associated with that variable. 
    It is not possible for a well-typed program to produce 
    an effect that does not use a variable that is used in the return type of that program.
    
  This must also be true of the γs that appear in types 
*)

Definition ctx_wf {n} (Γ : cbnContext n) := 
  forall i, ty_wf (fst (Γ i)) /\
  lazify_attrs (snd (Γ i)) = lazify_attrs (snd (Γ i)) γ+ lazify_attrs (attrs_in_type (fst (Γ i))) .
  
Lemma ctx_wf_insert {n} (Γ : cbnContext n) γ1 T1 :
  ctx_wf Γ ->
  ty_wf T1 ->
  lazify_attrs γ1 = lazify_attrs γ1 γ+ lazify_attrs (attrs_in_type T1) ->
  ctx_wf (cbnContext_insert T1 γ1 Γ).
Proof.
  unfold ctx_wf, cbnContext_insert in *. intros; simpl in *. destruct i. 
  - specialize (H f). destruct H. simpl. destruct (Γ f); simpl in *. 
    rewrite attrs_in_type_up. repeat rewrite lazify_cons; simpl.
    split. eapply ty_wf_up. auto.
    rewrite <-cvec_add_cons. rewrite cadd_idem. f_equal. auto.
  - simpl. rewrite attrs_in_type_up. repeat rewrite lazify_cons; simpl.
    split. eapply ty_wf_up. auto.
    rewrite <-cvec_add_cons. rewrite cadd_idem. f_equal. auto.
Qed.

Lemma ctx_wf_insert_two {n} (Γ : cbnContext n) γ1 γ2 T1 T2 :
  ctx_wf Γ ->
  ty_wf T1 ->
  ty_wf T2 ->
  lazify_attrs γ1 = lazify_attrs γ1 γ+ lazify_attrs (attrs_in_type T1) ->
  lazify_attrs γ2 = lazify_attrs γ2 γ+ lazify_attrs (attrs_in_type T2) ->
  ctx_wf (cbnContext_insert (Unused T↑ T1) (Unused .: γ1) (cbnContext_insert T2 γ2 Γ)).
Proof.
  intros. eapply ctx_wf_insert. eapply ctx_wf_insert; auto.
  eapply ty_wf_up; auto.
  rewrite attrs_in_type_up.
  repeat erewrite lazify_cons.
  rewrite <-cvec_add_cons. rewrite cadd_idem. rewrite <-H2. auto.
Qed.

Lemma derivation_valid : forall n (γ : attrs n) (Γ : cbnContext n) e T,
  cbnWt γ Γ e T ->
  ctx_wf Γ ->
  ty_wf_gamma γ T.
Proof with (eauto with cbnTyping).
  intros. induction H; intros; subst; unfold ty_wf_gamma in *; simpl in *; 
  repeat rewrite lazify_attrs_add;
  repeat rewrite <-lazify_attrs_idem...
  (* var *)
  - unfold lazify_attrs, env_set, attr_vector_add. 
    specialize (H0 i). rewrite <-H in H0. simpl in *. destruct H0. split... 
    apply functional_extensionality. intros.
    destruct (fin_eqb i x); simpl.
    + destruct (attrs_in_type A x); auto.
    + eapply equal_f in H1... 
  (* let *)
  - specialize (IHcbnWt1 H0). destruct IHcbnWt1.
    eapply ctx_wf_insert in H2... 
    eapply IHcbnWt2 in H2. clear IHcbnWt2.
    rewrite lazify_cons in H2. destruct H2.
    rewrite attrs_in_type_down.
    assert (lazify_attrs γ2 = lazify_attrs γ2 γ+ lazify_attrs (γ↓ attrs_in_type T2)). {
      apply functional_extensionality. intros i.
      apply equal_f with (x:=shift i) in H4; simpl in *... 
    }
    rewrite <-cvec_add_assoc. rewrite <-H5... split...
    eapply ty_wf_down...
  (* pair *)
  - edestruct IHcbnWt1...
    edestruct IHcbnWt2...
    repeat split...
    rewrite cvec_add_assoc. rewrite cvec_add_assoc.
    rewrite cvec_add_idem. rewrite cvec_add_sym. 
    rewrite <-cvec_add_assoc with (γ2:=lazify_attrs γ1).
    rewrite <-H3...  
    rewrite <-cvec_add_assoc. rewrite cvec_add_sym with (γ1:=lazify_attrs γ1). 
    rewrite cvec_add_assoc. rewrite <-H5...
  (* inl *)
  - edestruct IHcbnWt... destruct H3.
    repeat split...
    symmetry. erewrite cvec_add_idem_sides...
    rewrite cvec_add_sym with (γ1:=lazify_attrs γ'). 
    rewrite <-cvec_add_assoc with (γ2:=lazify_attrs γ'). 
    rewrite <-H4...
  (* inr *)
  - edestruct IHcbnWt... destruct H3.
    repeat split...
    symmetry. erewrite cvec_add_idem_sides...
    rewrite <-cvec_add_assoc.
    rewrite cvec_add_sym with (γ1:=lazify_attrs (attrs_in_type T1)). 
    rewrite cvec_add_assoc.
    rewrite <-cvec_add_assoc with (γ2:=lazify_attrs γ'). 
    rewrite <-H4...
    rewrite cvec_add_sym with (γ1:=lazify_attrs γ')...
  (* seq *)
  - edestruct IHcbnWt2... split...
    rewrite <-cvec_add_assoc. rewrite <-H3...
  (* split *)
  - specialize (IHcbnWt1 H0). destruct IHcbnWt1, H2, H4, H5.
    eapply ctx_wf_insert_two with (γ1:=γ1') (γ2:=γ2') in H2...
    eapply IHcbnWt2 in H2... destruct H2. clear IHcbnWt2. split...
    repeat eapply ty_wf_down...
    rewrite attrs_in_type_down. rewrite attrs_in_type_down.
    unfold down_attrs. repeat rewrite lazify_attrs_ren. 
    apply functional_extensionality. intros.
    repeat rewrite lazify_cons in H7.
    unfold attr_vector_add, ren_env. unfold attr_vector_add in H7.
    apply equal_f with (x:=(shift (shift x))) in H7. simpl in *. 
    rewrite <-cadd_assoc. rewrite <-H7...
  - specialize (IHcbnWt1 H0). destruct IHcbnWt1, H3, H6, H7. 
    eapply ctx_wf_insert in H3... 
    eapply ctx_wf_insert in H6... 
    eapply IHcbnWt2 in H3. clear IHcbnWt2. destruct H3.
    eapply IHcbnWt3 in H6. clear IHcbnWt3. destruct H6.
    rewrite attrs_in_type_down. split.
    eapply ty_wf_down...
    unfold down_attrs. repeat rewrite lazify_attrs_ren. 
    apply functional_extensionality. intros.
    repeat rewrite lazify_cons in H9.
    unfold attr_vector_add, ren_env. unfold attr_vector_add in H9.
    apply equal_f with (x:=(shift x)) in H9. simpl in *. 
    repeat rewrite <-cadd_assoc. f_equal. 
    repeat rewrite cadd_assoc. 
    rewrite cadd_sym with (c2:=lazify_attrs (attrs_in_type T2) (shift x)).
    repeat rewrite cadd_assoc. 
    rewrite cadd_sym with (c2:=lazify_attrs γ2 x). 
    rewrite <-H9...
  - destruct H2. eapply ctx_wf_insert in H3 as HΓup... 
    specialize (IHcbnWt HΓup). destruct IHcbnWt.
    assert (lazify_attrs γ' = lazify_attrs γ' γ+ lazify_attrs (γ↓ attrs_in_type T2)). {
      unfold down_attrs. repeat rewrite lazify_attrs_ren. 
      apply functional_extensionality. intros.
      repeat rewrite lazify_cons in H5.
      unfold attr_vector_add, ren_env. unfold attr_vector_add in H5.
      eapply equal_f with (x:=(shift x)) in H5... 
    }
    repeat split...
    rewrite cvec_add_sym with (γ2:=lazify_attrs (attrs_in_type T1)).  
    repeat rewrite <-cvec_add_assoc. rewrite <-H6.
    repeat rewrite cvec_add_assoc. 
    rewrite <-cvec_add_assoc with (γ2:=lazify_attrs γInput).
    rewrite <-H3. rewrite <-cvec_add_assoc. 
    rewrite cvec_add_sym with (γ1:=lazify_attrs γInput).
    rewrite cvec_add_assoc. rewrite cvec_add_idem...
  - specialize (IHcbnWt1 H0). destruct IHcbnWt1, H2, H4, H5.   
    specialize (IHcbnWt2 H0). destruct IHcbnWt2. 
    split. eapply ty_wf_down...
    rewrite attrs_in_type_down. 
    rewrite <-cvec_add_assoc. 
    rewrite cvec_add_sym with (γ2:=lazify_attrs γInput).
    repeat rewrite <-cvec_add_assoc. 
    rewrite <-H4...
  - edestruct IHcbnWt... split... clear IHcbnWt. 
    apply functional_extensionality. intros x. 
    unfold lazify_attrs, attr_vector_add, attr_vector_le in *.
    apply equal_f with (x:=x) in H3. specialize (H1 x). 
    destruct (γ x), (γ' x), (attrs_in_type T x); simpl in *; try contradiction...
Qed.

Lemma attrs_in_type_translate {n} (T : CbnTy n) B γ :
  translateType T = (B, γ) ->
  lazify_attrs (attrs_in_type T) = lazify_attrs γ.
Proof.
  induction T; intros; simpl in *.
  - sinvert H. auto.
  - destruct (translateType T1), (translateType T2). sinvert H.
    repeat rewrite lazify_attrs_add.
    erewrite IHT1; eauto. clear IHT1.
    erewrite IHT2; eauto. clear IHT2.
    repeat rewrite <-lazify_attrs_idem.
    rewrite cvec_add_sym. 
    repeat rewrite cvec_add_assoc.
    rewrite cvec_add_sym. 
    repeat rewrite cvec_add_assoc. auto.
  - destruct (translateType T1), (translateType T2). sinvert H.
    repeat rewrite lazify_attrs_add.
    erewrite IHT1; eauto. clear IHT1.
    erewrite IHT2; eauto. clear IHT2.
    repeat rewrite <-lazify_attrs_idem.
    rewrite cvec_add_sym. 
    repeat rewrite cvec_add_assoc.
    rewrite cvec_add_sym. 
    repeat rewrite cvec_add_assoc. auto.
  - destruct (translateType T1), (translateType T2). sinvert H.
    repeat rewrite lazify_attrs_add.
    erewrite IHT1; eauto. clear IHT1.
    unfold down_attrs.
    rewrite lazify_attrs_ren.
    erewrite IHT2; eauto. clear IHT2.
    rewrite lazify_attrs_ren.
    rewrite <-lazify_attrs_idem.
    repeat rewrite <-cvec_add_assoc. f_equal.
    rewrite cvec_add_sym. auto. 
Qed. 

Lemma translation_correct :
    forall n (γ : attrs n) (Γ : cbnContext n) e T B γ',
    cbnWt γ Γ e T ->
    ctx_wf Γ ->
    (B, γ') = translateType T ->
    CWt (γ γ+ γ') (translateContext Γ) (translateTerm e) B.
Proof with (eauto with trans typing cbnTyping attributes).
    intros. generalize dependent γ'. generalize dependent B. induction H; intros.
    (* var *) 
    - subst. simpl. econstructor... destruct (Γ i). sinvert H. 
      unfold env_set, attr_vector_add. apply functional_extensionality. intros x.
      destruct (fin_eqb i x); simpl; auto. destruct (a x), (γ'0 x); auto.
    (* unit *)
    - subst. sinvert H1. econstructor...
    (* let *)
    - subst. simpl. destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      specialize (IHcbnWt1 H0 c a ltac:(auto)).
      eapply derivation_valid in H... destruct H. 
      eapply ctx_wf_insert in H... 
      specialize (IHcbnWt2 H c0 a0 ltac:(auto)).  
      erewrite translateTypeDownOne in H4... sinvert H4. 
      erewrite contextTranslationHom in IHcbnWt2...
      unfold cbnContext_insert in H.
      specialize (H None); simpl in H.
      eapply T_Let with (q:=q C+ a0 None)...
      3: unfold down_compTy_until; erewrite down_ty_one...
      replace ((q C+ a0 None) .: (γ2 γ+ (γ↓ a0))) with (q .: γ2 γ+ a0)...
      replace q with (q C+ Unused)... erewrite cvec_add_cons... 
      rewrite cadd_zero_ident_r. f_equal. unfold down_attrs.
      rewrite <-(scons_inversion a0)...
      rewrite attrs_in_type_up in H. 
      repeat rewrite lazify_cons in H. simpl in H.
      rewrite <-cvec_add_cons in H. rewrite cadd_idem in H.
      eapply attrs_in_type_translate in h1. rewrite h1 in H. destruct H.
      assert (lazify_attrs γ1 = lazify_attrs γ1 γ+ lazify_attrs a). {
        apply functional_extensionality. intros i.
        apply equal_f with (x:=Some i) in H3; simpl in *...
      }
      rewrite lazify_attrs_add. rewrite <-H4.
      rewrite cvec_add_assoc...
    (* pair *)
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. subst.
      sinvert H3. econstructor. econstructor...
      repeat rewrite <-lazify_attrs_add.
      f_equal. repeat rewrite cvec_add_assoc...
      rewrite cvec_add_sym. repeat rewrite cvec_add_assoc...
      rewrite cvec_add_sym. repeat rewrite cvec_add_assoc... f_equal.
      rewrite cvec_add_sym. rewrite cvec_add_sym with (γ2:=a). 
      repeat rewrite <-cvec_add_assoc... f_equal. 
      rewrite cvec_add_assoc. rewrite cvec_add_idem...
    (* inl *) 
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. subst.
      sinvert H4. econstructor. econstructor... econstructor... 
      repeat rewrite lazify_attrs_add. 
      eapply attrs_in_type_translate in h2. rewrite <-h2.
      rewrite H2. rewrite cvec_add_idem. destruct H3. rewrite <-H3. 
      repeat rewrite <-cvec_add_assoc. rewrite cvec_add_idem. 
      rewrite cvec_add_sym with (γ2:=lazify_attrs γ''). 
      rewrite <-H3. rewrite cvec_add_sym with (γ2:=lazify_attrs γ''). 
      repeat rewrite cvec_add_assoc. rewrite cvec_add_idem...
    (* inr *) 
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H4. econstructor. econstructor... econstructor... 
      repeat rewrite lazify_attrs_add. 
      eapply attrs_in_type_translate in h1. rewrite <-h1.
      rewrite H2. rewrite cvec_add_idem. destruct H3. rewrite <-H3. 
      repeat rewrite <-cvec_add_assoc. rewrite cvec_add_idem. 
      rewrite cvec_add_sym with (γ2:=lazify_attrs γ''). 
      repeat rewrite cvec_add_assoc. rewrite <-H3. rewrite cvec_add_idem...
    (* seq *)
    - simpl in *.  
      destruct (translateType T) eqn:h1. sinvert H3.
      econstructor... econstructor... 
      eapply type_pres_renaming...
      eapply shift_wb. eapply is_default_ty_shift. eapply is_ren_ty_shift. 
      eapply functional_extensionality. intros x. destruct x; simpl...
      rewrite cvec_add_zeroes_ident_r. rewrite cvec_add_assoc... apply down_ty_back.
    (* split *)
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      destruct (translateType T') eqn:h3. subst.
      erewrite translateTypeDownTwo in H4... sinvert H4.
      eapply T_Let with (q:=Strict) (γ2:=γ2 γ+ (γ↓ (γ↓ a1))) 
        (B':= up_Ty Unused (down_ty (down_ty c1)))... 
      3: { unfold down_compTy_until. rewrite <-down_ty_back... }
      eapply T_Split with (γ1:=unused_vector <- Strict @ var_zero) (γ2:=Unused.:(γ2 γ+ (γ↓ (γ↓ a1)))) 
        (q1:=q1 C+ a1 var_zero) (q2:=q2 C+ a1 (shift var_zero))
        (A1:=(up_Ty Unused (VThunk (γ1' γ+ a) c))) (A2:=(up_Ty Unused (VThunk (γ2' γ+ a0) c0)))...
      + eapply type_pres_renaming.
        3: eapply is_default_ty_up2_ren.
        3: eapply is_ren_ty_up2_ren.
        2: eapply up2_ren_wb...
        erewrite contextTranslationHom in IHcbnWt2...
        2: erewrite <-translateTypeUp... 
        erewrite contextTranslationHom in IHcbnWt2...
        rewrite <-cvec_add_cons in IHcbnWt2. simpl in *. 
        rewrite cvec_add_cons. rewrite cvec_add_cons.
        eapply IHcbnWt2.
        eapply derivation_valid in H... destruct H, H, H3, H4. 
        eapply ctx_wf_insert_two... f_equal... 
        apply functional_extensionality. intros. 
        destruct x; simpl; auto. destruct f; simpl; auto.
      + unfold unused_vector, env_set, attr_vector_add. 
        apply functional_extensionality. intros.
        destruct x; simpl...
      + erewrite <-down_compTy_twice. unfold down_compTy_until.
        repeat rewrite down_ty_one. 
        repeat erewrite translateTypeDownOne...
        apply up_down_after_two.
        Unshelve. all:lia.  
      + repeat erewrite lazify_attrs_add.
        eapply derivation_valid in H... simpl in *. destruct H, H, H3, H4.
        eapply derivation_valid in H1... 
        2: eapply ctx_wf_insert_two... destruct H1.
        eapply attrs_in_type_translate in h1. rewrite <-h1.
        eapply attrs_in_type_translate in h2. rewrite <-h2.
        rewrite <-cvec_add_assoc. f_equal.
        repeat erewrite <-lazify_attrs_add. 
        eapply cvec_lazy_add...
        rewrite <-cvec_add_assoc.
        rewrite cvec_add_sym with (γ2:=(γ1' γ+ γ2')).
        rewrite cvec_add_assoc...
    (* case *)
    - simpl in *.  
      destruct (translateType TL1) eqn:hl1, (translateType TR1) eqn:hr1, 
        (translateType T2) eqn:h2, (translateType T3) eqn:h3. subst.
      pose proof H6. 
      rewrite H5 in H3. 
      erewrite translateTypeDownOne in H6... sinvert H6.
      erewrite translateTypeDownOne in H3... sinvert H3.
      erewrite contextTranslationHom in IHcbnWt2... 
      erewrite contextTranslationHom in IHcbnWt3...
      eapply derivation_valid in H... destruct H. simpl in H3. destruct H, H4, H8. 
      eapply T_Let with (q:=Strict) (γ2:= γ2 γ+ γ↓ a1) (B' := up_Ty Unused (down_ty c1))...
      3: { unfold down_compTy_until. rewrite <-down_ty_back... } 
      eapply T_Case with (γ1:=unused_vector <- Strict @ var_zero) 
        (γ2:=Unused .: (γ2 γ+ γ↓ a1)) (q1:= q1 C+ a1 var_zero) (q2:=q2 C+ a2 var_zero)... 
      + econstructor... econstructor. 
      + eapply type_pres_renaming...
        eapply IHcbnWt2... eapply ctx_wf_insert... 
        replace (q1 .: γ2 γ+ a1) with ((q1 C+ a1 var_zero) .: (γ2 γ+ γ↓ a1))...
        eapply up_ren_wb... 
        apply functional_extensionality. intros x. destruct x; simpl; auto.
        eapply is_default_ty_up_ren. eapply is_ren_ty_up_ren.
      + eapply type_pres_renaming...
        eapply IHcbnWt3... eapply ctx_wf_insert...  
        replace (q2 .: γ2 γ+ a2) with ((q2 C+ a2 var_zero) .: (γ2 γ+ γ↓ a2))...
        rewrite H7. eapply up_ren_wb... 
        apply functional_extensionality. intros x. destruct x; simpl; auto.
        eapply is_default_ty_up_ren. eapply is_ren_ty_up_ren. 
      + unfold unused_vector, env_set, attr_vector_add. 
        apply functional_extensionality. intros.
        destruct x; simpl...  
      + unfold down_compTy_until. rewrite down_ty_one... apply up_down_after_one.
      + rewrite H6. unfold down_compTy_until. rewrite down_ty_one... apply up_down_after_one.
      + repeat erewrite lazify_attrs_add.
        eapply attrs_in_type_translate in hl1. rewrite <-hl1.
        eapply attrs_in_type_translate in hr1. rewrite <-hr1.
        repeat rewrite cvec_add_assoc. f_equal. 
        repeat rewrite <-cvec_add_assoc. f_equal. 
        repeat rewrite cvec_add_sym with (γ1:=γ2).
        repeat rewrite cvec_add_assoc. f_equal.
        repeat rewrite cvec_add_sym with (γ2:= lazify_attrs γ2').
        rewrite cvec_add_sym with (γ2:= lazify_attrs (attrs_in_type TR1)).
        rewrite <-cvec_add_assoc. rewrite cvec_add_sym in H. rewrite <-H. 
        rewrite cvec_add_assoc... rewrite <-H4...
    (* abs *)
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H4. 
      eapply T_Abs with (q:=q C+ a0 None).
      2: unfold down_compTy_until; rewrite down_ty_one... 
      erewrite contextTranslationHom in IHcbnWt...
      rewrite cvec_add_assoc. rewrite cvec_add_sym with (γ2:=γ' γ+ (γ↓ a0)).
      repeat rewrite <-cvec_add_assoc.
      rewrite cvec_add_sym with (γ1:=γ↓ a0). 
      repeat rewrite cvec_add_assoc. rewrite <-add_lazy_idem.
      repeat rewrite <-cvec_add_assoc.
      rewrite cvec_add_cons. unfold down_attrs. destruct H2.
      assert (ctx_wf (cbnContext_insert T1 γInput Γ)). 
      eapply ctx_wf_insert... 
      eapply IHcbnWt... f_equal.
      rewrite scons_inversion. f_equal.
      eapply attrs_in_type_translate in h1. rewrite <-h1.
      eapply attrs_in_type_translate in h2. 
      symmetry. rewrite cvec_add_assoc. rewrite <-H3.
      rewrite cvec_add_sym. apply cvec_lazy_add. 
      eapply functional_extensionality. intros x.
      apply equal_f with (x:= x) in H1.
      unfold down_attrs in H1.
      rewrite lazify_attrs_ren in H1. rewrite h2 in H1.
      unfold ren_env, lazify_attrs, attr_vector_add in *...
    (* app *)
    - subst. simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2') eqn:h2'.
      erewrite translateTypeDownOne in H4... sinvert H4.
      econstructor...
      eapply derivation_valid in H...  
      eapply derivation_valid in H1... destruct H, H1. simpl in *.
      destruct H, H4, H5. 
      eapply attrs_in_type_translate in h1.
      eapply attrs_in_type_translate in h2'.
      repeat rewrite <-cvec_add_assoc. 
      rewrite cvec_add_sym with (γ2:=γ↓ a0).
      rewrite lazify_attrs_add.
      rewrite cvec_add_sym with (γ1:=lazify_attrs a).
      rewrite <-cvec_add_assoc with (γ2:=lazify_attrs a).
      rewrite cvec_add_idem...
      repeat rewrite cvec_add_assoc. apply cvec_lazy_add. 
      repeat rewrite lazify_attrs_add. 
      unfold down_attrs in *. rewrite lazify_attrs_ren. rewrite <-h2'.
      clear IHcbnWt1. clear IHcbnWt2. rewrite <-h1. 
      clear h1. clear h2'. clear c0. clear a0. clear a. 
      apply functional_extensionality. intros.
      apply equal_f with (x:=x) in H.
      apply equal_f with (x:=x) in H2.
      apply equal_f with (x:=x) in H4.
      apply equal_f with (x:=x) in H3.
      unfold lazify_attrs, attr_vector_add, ren_env in *; simpl in *.
      destruct (γ1 x), (γ3 x), (attrs_in_type T1 x), 
        (attrs_in_type T2' (shift x)), (γInput x); simpl in *; try congruence.
    (* sub *)
    - simpl in *. destruct (translateType T) eqn:h1.
      sinvert H2...
Qed.

Theorem translation_correct_returner :
    forall n (γ : attrs n) (Γ : cbnContext n) e T A γ',
    ctx_wf Γ ->
    cbnWt γ Γ e T ->
    (CF A, γ') = translateType T ->
    CWt γ (translateContext Γ) (translateTerm e) (CF A).
Proof with (eauto with trans typing cbnTyping attributes).
  intros.
  eapply translation_correct in H0 as Hwt...
  eapply derivation_valid in H0... destruct H0.
  pose proof H1... symmetry in H3.
  eapply attrs_in_type_translate in H3. 
  rewrite H3 in H2.
  eapply cvec_lazy_add in H2.  
  destruct T; simpl in *; try destruct (translateType T1), (translateType T2); sinvert H1...
  - rewrite cvec_add_zeroes_ident_r in Hwt...
  - destruct H0, H0. rewrite <-lazify_attrs_idem in H2. rewrite <-H2 in Hwt...
  - destruct H0, H0. rewrite <-lazify_attrs_idem in H2. rewrite <-H2 in Hwt...
Qed.

Lemma interpretation :
     forall n (γ : attrs n) (Γ : cbnContext n) e τ (ρ : env n) A,
     ctx_wf Γ ->
     cbnWt γ Γ e τ ->
     semtyping.ρ_ok ρ (translateContext Γ) ->
     CF A = fst (translateType τ) ->
     exists T, EvalComp γ ρ (translateTerm e) T.
Proof with (eauto).
     intros.
     destruct (translateType τ) eqn:h... simpl in *. subst.  
     eapply translation_correct_returner in H...
     eapply fundamental_lemma in H... 
     unfold semtyping.SemCWt in H. edestruct H... destruct H2. simpl in H3. 
     destruct H3, H3. subst...  
Qed.