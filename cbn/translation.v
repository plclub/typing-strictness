Require Export strictness.cbn.typing.
Require Export strictness.cbpv.renaming.
Require Export strictness.cbpv.soundness. 
From Hammer Require Import Tactics.
Require Import Coq.Program.Equality.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.

(* CBN to CBPV type translation, as in Figure 11 *)
Fixpoint translateType {n} (T : CbnTy n) : CompTy n * attrs n :=
    match T with
    | TUnit => (CF VUnit, lazyvector)
    | TSum γ1' T1 γ2' T2 =>
        let '(A1, γ1) := translateType T1 in 
        let '(A2, γ2) := translateType T2 in 
        (CF (VSum (VThunk (γ1' γ+ γ1) A1) (VThunk (γ2' γ+ γ2) A2)), lazyvector)
    | TProd γ1 T1 γ2 T2 =>
        let '(A1, γ1') := translateType T1 in 
        let '(A2, γ2') := translateType T2 in 
        (CF (VProd (VThunk (γ1 γ+ γ1') A1) (VThunk (γ2 γ+ γ2') A2)), lazyvector)
    | TArrow γInput q γ T1 T2 =>
        let '(A, γ1') := translateType T1 in 
        let '(B, γ2') := translateType T2 in 
        (CAbs (q C+ γ2' None) (VThunk (γInput γ+ γ1') A) (down_ty B), γ γ+ (γ↓ γ2'))
    end.

Lemma down_map_up n m k (ξ : attrs n -> attrs m) (T : Ty (S n) k) :
  map_Ty ξ (down_ty T) = down_ty (map_Ty (up_map ξ) T).
Proof with (eauto).
  induction T; intros; unfold down_ty; simpl; f_equal...
Qed.

Lemma translateTypeMap {n m} (ξ : attrs n -> attrs m) (T : CbnTy n) B γ:
    (B, γ) = translateType T ->
    ξ lazyvector = lazyvector ->
    (forall γ1 γ2, ξ (γ1 γ+ γ2) = ξ γ1 γ+ ξ γ2) ->
    (map_Ty ξ B, ξ γ) = translateType (map_cbnTy ξ T).
Proof with (eauto with attributes).
    intros. generalize dependent m. generalize dependent B. generalize dependent γ. 
    induction T; intros; simpl in *.
    - sinvert H. repeat f_equal... 
    - destruct (translateType T1), (translateType T2). sinvert H. simpl. 
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal... 
    - destruct (translateType T1), (translateType T2). sinvert H. simpl.    
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal... 
    - destruct (translateType T1), (translateType T2). sinvert H. simpl.
      erewrite <-IHT1... erewrite <-IHT2... repeat f_equal...
      + apply down_map_up.
      + unfold up_map. apply functional_extensionality. intros j.
        destruct j...
        unfold ren_env, lazyvector in *...
        rewrite H0...
      + intros. unfold up_map. apply functional_extensionality. intros j.
        destruct j...     
        unfold ren_env, attr_vector_add in *. 
        rewrite H1...
Qed.

Lemma translateTypeUp {n} (T : CbnTy n) B γ:
    (B, γ) = translateType T ->
    (up_Ty Lazy B, Lazy .: γ) = translateType (Lazy T↑ T).
Proof with (eauto with attributes).
    unfold up_Ty, up_cbnTy. intros.
    eapply translateTypeMap...
    intros. rewrite <-cvec_add_cons. simpl...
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

(* CBN to CBPV typing context translation, as in Figure 11 *)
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

(* CBN to CBPV term translation, as in Figure 11 *)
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

(* Lemma 4.4 *)
Lemma translation_correct :
    forall n (γ : attrs n) (Γ : cbnContext n) e T B γ',
    cbnWt γ Γ e T ->
    (B, γ') = translateType T ->
    CWt (γ γ+ γ') (translateContext Γ) (translateTerm e) B.
Proof with (eauto with trans typing cbnTyping attributes).
    intros. generalize dependent γ'. generalize dependent B. induction H; intros.
    (* var *) 
    - subst. simpl. econstructor... destruct (Γ i). sinvert H. 
      unfold env_set, attr_vector_add. apply functional_extensionality. intros x.
      destruct (fin_eqb i x); simpl; auto. destruct (a x), (γ'0 x); auto.
    (* unit *)
    - subst. sinvert H0. econstructor...
    (* let *)
    - subst. simpl. destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2. 
      erewrite translateTypeDownOne in H2... sinvert H2. 
      erewrite contextTranslationHom in IHcbnWt2...
      eapply T_Let with (q:=q C+ a0 None)...
      2: unfold down_compTy_until; erewrite down_ty_one...
      replace ((q C+ a0 None) .: (γ γ+ (γ↓ a0))) with (q .: γ γ+ a0)...
      replace q with (q C+ Lazy)... erewrite cvec_add_cons... 
      rewrite cadd_zero_ident_r. apply functional_extensionality. 
      unfold attr_vector_add.
      intros x. destruct x; simpl...
    (* pair *)
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H2. econstructor. econstructor...
    (* inl *) 
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H1. econstructor. econstructor...
    (* inr *) 
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H1. econstructor. econstructor...
    (* seq *)
    - simpl in *. 
      destruct (translateType T) eqn:h1. sinvert H2.
      econstructor... econstructor... 
      eapply type_pres_renaming...
      eapply shift_wb. eapply is_default_ty_shift. eapply is_ren_ty_shift. 
      eapply functional_extensionality. intros x. destruct x; simpl...
      rewrite cvec_add_zeroes_ident_r. rewrite cvec_add_assoc... apply down_ty_back.
    (* split *)
    - simpl in *. clear H. clear H0.
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      destruct (translateType T') eqn:h3. subst.
      erewrite translateTypeDownTwo in H3... sinvert H3.
      eapply T_Let with (q:=Strict) (γ2:=γ2 γ+ (γ↓ (γ↓ a1))) 
        (B':= up_Ty Lazy (down_ty (down_ty c1)))... 
      3: { unfold down_compTy_until. rewrite <-down_ty_back... } 
      eapply T_Split with (γ1:=lazyvector <- Strict @ var_zero) (γ2:=Lazy.:(γ2 γ+ (γ↓ (γ↓ a1)))) 
        (q1:=q1 C+ a1 var_zero) (q2:=q2 C+ a1 (shift var_zero))
        (A1:=(up_Ty Lazy (VThunk (γ1' γ+ a) c))) (A2:=(up_Ty Lazy (VThunk (γ2' γ+ a0) c0)))...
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
        f_equal... 
        apply functional_extensionality. intros. 
        destruct x; simpl; auto. destruct f; simpl; auto.
      + unfold lazyvector, env_set, attr_vector_add. 
        apply functional_extensionality. intros.
        destruct x; simpl...
      + erewrite <-down_compTy_twice. unfold down_compTy_until.
        repeat rewrite down_ty_one. 
        repeat erewrite translateTypeDownOne...
        apply up_down_after_two.
        Unshelve. all:lia.  
      + rewrite cvec_add_zeroes_ident_r. rewrite cvec_add_assoc... 
    (* case *)
    - simpl in *.  
      destruct (translateType TL1) eqn:hl1, (translateType TR1) eqn:hr1, 
        (translateType T2) eqn:h2, (translateType T3) eqn:h3. subst.
      pose proof H5. 
      rewrite H4 in H2. 
      erewrite translateTypeDownOne in H5... sinvert H5.
      erewrite translateTypeDownOne in H2... sinvert H2.
      erewrite contextTranslationHom in IHcbnWt2... 
      erewrite contextTranslationHom in IHcbnWt3... 
      eapply T_Let with (q:=Strict) (γ2:= γ2 γ+ γ↓ a1) (B' := up_Ty Lazy (down_ty c1))...
      2: rewrite cvec_add_zeroes_ident_r; rewrite H6; rewrite cvec_add_assoc... 
      2: { unfold down_compTy_until. rewrite <-down_ty_back... } 
      eapply T_Case with (γ1:=lazyvector <- Strict @ var_zero) 
        (γ2:=Lazy .: (γ2 γ+ γ↓ a1)) (q1:= q1 C+ a1 var_zero) (q2:=q2 C+ a2 var_zero)... 
      + econstructor... econstructor. 
      + eapply type_pres_renaming... 
        replace (q1 .: γ2 γ+ a1) with ((q1 C+ a1 var_zero) .: (γ2 γ+ γ↓ a1))... eapply up_ren_wb... 
        apply functional_extensionality. intros x. destruct x; simpl; auto.
        eapply is_default_ty_up_ren. eapply is_ren_ty_up_ren.
      + eapply type_pres_renaming... 
        replace (q2 .: γ2 γ+ a2) with ((q2 C+ a2 var_zero) .: (γ2 γ+ γ↓ a2))...
        rewrite H6. eapply up_ren_wb... 
        apply functional_extensionality. intros x. destruct x; simpl; auto.
        eapply is_default_ty_up_ren. eapply is_ren_ty_up_ren. 
      + unfold lazyvector, env_set, attr_vector_add. 
        apply functional_extensionality. intros.
        destruct x; simpl...  
      + unfold down_compTy_until. rewrite down_ty_one... apply up_down_after_one.
      + rewrite H5. unfold down_compTy_until. rewrite down_ty_one... apply up_down_after_one.
    (* abs *)
    - simpl in *. 
      destruct (translateType T1) eqn:h1, (translateType T2) eqn:h2.
      sinvert H1. rewrite cvec_add_zeroes_ident_l. 
      eapply T_Abs with (q:=q C+ a0 None).
      2: unfold down_compTy_until; rewrite down_ty_one... 
      erewrite contextTranslationHom in IHcbnWt... 
      rewrite cvec_add_cons. unfold down_attrs. rewrite <-scons_inversion...
    (* app *)
    - subst. simpl in *. clear H. clear H0. 
      destruct (translateType T1) eqn:h1, (translateType T2') eqn:h2'.
      erewrite translateTypeDownOne in H3... sinvert H3.
      econstructor... 
      rewrite cvec_add_zeroes_ident_r... rewrite cvec_add_assoc... 
    (* sub *)
    - simpl in *. destruct (translateType T) eqn:h1.
      sinvert H1...
Qed.

(* Theorem 4.5 *)
Theorem translation_correct_returner :
    forall n (γ : attrs n) (Γ : cbnContext n) e T A γ',
    cbnWt γ Γ e T ->
    (CF A, γ') = translateType T ->
    CWt γ (translateContext Γ) (translateTerm e) (CF A).
Proof with (eauto with trans typing cbnTyping attributes).
  intros.
  eapply translation_correct in H...
  assert (γ' = lazyvector). {
    destruct T; simpl in *;try destruct (translateType T1), (translateType T2); sinvert H0...
  }
  subst. rewrite cvec_add_zeroes_ident_r in H...
Qed.

(* Theorem 4.6 *)
Theorem interpretation :
     forall n (γ : attrs n) (Γ : cbnContext n) e τ (ρ : env n) A,
     cbnWt γ Γ e τ ->
     semtyping.ρ_ok ρ (translateContext Γ) ->
     CF A = fst (translateType τ) ->
     exists W, EvalComp γ ρ (translateTerm e) (Return W).
Proof with (eauto).
     intros.
     destruct (translateType τ) eqn:h... simpl in *. subst.  
     eapply translation_correct_returner in H...
     eapply fundamental_lemma in H... 
     unfold semtyping.SemCWt in H. edestruct H... destruct H1. simpl in H2. 
     destruct H2, H2. subst...  
Qed.