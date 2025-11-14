Require Export strictness.cbpv.typing strictness.cbpv.semantics.
From Hammer Require Import Tactics.
Require Import Coq.Program.Equality.
Require Import Coq.Logic.Eqdep_dec.
Require Import Coq.Arith.Peano_dec.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.

(* Logical Relation for Lazy correctness, as in Figure 12 *)
Fixpoint LR {n k} (τ : Ty n k) (C : Clos k) mLower (γCtx : attrs n) :=
    (match τ in Ty _ k return Clos k -> Prop with
    | VUnit => fun C => C = Unit
    | VThunk γ B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (HInner : mOuter <= mInner) (Hn : mOuter <= n) (HLower : mLower <= mOuter), 
        down_env_until γ mOuter Hn = γScoped /\
        down_env_until γInner mOuter HInner = γScoped /\
        C = Thunk mOuter mInner γScoped ρ M /\ 
        (forall (Hnlower : mLower <= n), 
          (down_env_until γCtx mLower Hnlower) γS<= (down_env_until γ mLower Hnlower) -> 
        exists T, EvalComp γInner ρ M T /\ LR B (mOuter T↓ T) mLower γCtx)
    | VProd A1 A2 => fun C => exists W1 W2,
      C = Pair W1 W2 /\ LR A1 W1 mLower γCtx /\ LR A2 W2 mLower γCtx
    | VSum A1 A2 => fun C => exists W',
      (C = Inl W' /\ LR A1 W' mLower γCtx) \/ (C = Inr W' /\ LR A2 W' mLower γCtx)
    | CF A => fun C => exists W, C = Return W /\ LR A W mLower γCtx
    | CAbs q A B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (Hn : mOuter <= n) (HInner : mOuter <= mInner) (HLower : mLower <= mOuter),  
      down_env_until γInner mOuter HInner = γScoped /\
      C = Closure mOuter mInner γScoped ρ M /\
      (forall W, LR A W mLower γCtx -> 
        exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ) M T /\ LR B (mOuter T↓ T) mLower γCtx)
    end) C
. 

Lemma lr_well_scoped : forall n k (τ : Ty n k) C mLower γCtx, 
  LR τ C mLower γCtx -> well_scoped_clos C n.
Proof with eauto.
  induction τ; intros; simpl in *; subst; simpl in *...
  - destruct H as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
    decompose [and] HB. subst. simpl... 
  - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. split...
  - destruct H. destruct H; destruct H; subst; simpl...
  - destruct H as [mOuter [mInner [γScoped [γ' [ρ' [M' [Hn [Houter [HLower [Hγ [HT HW]]]]]]]]]]]. subst; simpl...
  - destruct H. destruct H. subst; simpl...
Qed.    

Lemma lr_value_not_absent : forall n (A : ValTy n) W mLower γCtx,
  LR A W mLower γCtx -> W <> Absent.
Proof with eauto.
  intros. unfold ValTy in A. dependent induction A; simpl in H; subst; try congruence.
  - destruct H as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
    decompose [and] HB. subst. congruence. 
  - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. congruence.
  - destruct H. destruct H; destruct H; subst; simpl; congruence.
Qed. 

(* Lazy logical relation stable under renamings and rescopings *)
Lemma lr_ok_rename : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) γCtx, 
  (LR (down_ty_until τ m H) C mLower (down_env_until γCtx m H) -> LR τ C mLower γCtx)
with lr_ok_rescope : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) γCtx, 
  (LR τ C mLower γCtx -> LR (down_ty_until τ m H) (down_clos m C) mLower (down_env_until γCtx m H)).
Proof with (eauto with attributes).
  - clear lr_ok_rename. induction τ; intros; simpl in *...
    + destruct H0 as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
      destruct HB as [Hγ [HγInner [HC HImp]]]. 
      assert (min mOuter m = mOuter) by lia. assert (mOuter <= n) by lia. 
      erewrite down_env_twice with (H':= H1) in Hγ... subst. 
      simpl in *. exists mOuter. exists mInner. do 7 eexists. lia. 
      split... split... split... intros.
      assert (mLower <= m) by lia.
      specialize (HImp ltac:(auto)).
      repeat erewrite down_env_twice in HImp. 
      edestruct HImp as [T [Heval HLRC]]...
    + destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. repeat eexists... 
    + sinvert H0... simpl in *. destruct H1; destruct H0; subst; eexists...
    + intros. destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Hn [Houter [HLower [Hγ [HT HW]]]]]]]]]]]. subst.
      exists mOuter. do 6 eexists. lia. eexists. eexists. lia. split... split... intros.
      assert (LR (down_valTy_until τ1 m H) (mOuter W↓ W) mLower (down_env_until γCtx m H)). {
        replace mOuter with (min m mOuter) by lia. erewrite <-down_value_twice.
        assert (mOuter <= n) by lia. 
        eapply lr_ok_rescope with (m:=mOuter) (H:=H1) in H0. eapply IHτ1 in H0. apply lr_ok_rescope... all:lia.
      } 
      edestruct HW... 
      destruct H2. erewrite down_value_twice in H2. Unshelve. all: try lia.
      replace (min mOuter mOuter) with mOuter in H2 by lia.
      eapply IHτ2 in H3. eexists. split...
      Unshelve. all: auto.  
    + sinvert H0... destruct H1. subst. simpl... 
  - clear lr_ok_rescope. induction τ; intros; simpl in *...
    + subst... 
    + destruct H0 as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
      destruct HB as [Hγ [HγInner [HC HImp]]]. 
      simpl in *. remember (min mOuter m) as mMin. assert (mMin <= n) by lia. assert (mMin <= mOuter) by lia.
      exists mMin. exists mInner. exists (down_env_until γScoped mMin H1). exists γInner. subst. do 5 eexists. lia. split. 
      erewrite down_env_twice... split. erewrite <-HγInner. erewrite down_env_twice... simpl. split. f_equal.
      eapply down_env_until_uip.
      intros. assert (mLower <= mOuter) by lia. assert (mLower <= n) by lia.
      repeat erewrite down_env_twice in H2.
      Unshelve. all: auto. 
      specialize (HImp ltac:(auto) ltac:(auto)). 
      edestruct HImp as [T [Heval HLRC]]...
      eapply IHτ with (m:=m) in HLRC... 
      Unshelve. all:auto. unfold down_comp in HLRC. 
      rewrite down_clos_twice in HLRC. unfold down_comp. 
      eexists. split... rewrite Nat.min_comm... lia. lia.
    + destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. repeat eexists... 
    + sinvert H0... simpl in *. destruct H1; destruct H0; subst; simpl; eexists...
    + intros. destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Hn [Houter [HLower [Hγ [HT HW]]]]]]]]]]]. subst.
      exists (min mOuter m). do 6 eexists. lia. eexists. eexists. lia. split... simpl. split. 
      erewrite down_env_twice... intros.
      assert (LR τ1 (m W↓ W) mLower γCtx). { apply lr_ok_rename in H0... }
      edestruct HW... 
      destruct H2. erewrite down_value_twice in H2. 
      eexists. split...
      eapply IHτ2 with (m:=m) in H3... unfold down_comp in *.
      rewrite down_clos_twice in H3... unfold down_comp...
      replace (min m mOuter) with (min mOuter m) in H3 by lia...
      Unshelve. all: lia.
    + intros. sinvert H0... destruct H1. subst. simpl...
Qed.     

Lemma lr_ok_rename_down_type_and_comp : forall n (B : CompTy n) T m (H : m <= n) mLower γCtx,
  mLower <= m ->
  LR B T mLower γCtx -> 
  LR (down_compTy_until B m H) (m T↓ T) mLower (down_env_until γCtx m H).
Proof. intros. apply lr_ok_rescope; eauto. Qed.

Lemma lr_ok_rename_up_type : forall n k (τ : Ty n k) C m (H : m <= n) mLower γCtx, 
  mLower <= m ->
  LR (down_ty_until τ m H) C mLower (down_env_until γCtx m H) -> 
  LR τ C mLower γCtx.
Proof. intros. eapply lr_ok_rename; eauto. Qed.

Lemma lr_ok_rename_up_comp_type : forall n (B : CompTy n) T m (H : m <= n) mLower γCtx, 
  mLower <= m ->
  LR (down_compTy_until B m H) T mLower (down_env_until γCtx m H) -> 
  LR B T mLower γCtx.
Proof. intros. eapply lr_ok_rename_up_type; eauto. Qed.

Lemma lr_ok_rescope_down_comp : forall n (B : CompTy n) T m (H : m <= n) mLower γCtx,
  mLower <= m ->
  LR B T mLower γCtx -> 
  LR B (m T↓ T) mLower γCtx.
Proof.  
  intros. eapply lr_ok_rename_down_type_and_comp in H1. 
  eapply lr_ok_rename_up_comp_type in H1; eauto.
  Unshelve. all: auto.
Qed. 

Lemma lr_ok_up : forall n k (τ : Ty n k) (A : ValTy n) C q q' mLower γCtx,
  mLower <= n ->
  LR τ C mLower γCtx -> 
  LR (up_Ty q' τ) C mLower (q .: γCtx).
Proof.
  intros. eapply lr_ok_rename_up_type with (m:=n). lia. rewrite <-down_ty_back. 
  repeat erewrite <-down_env_one. unfold ren_env; eauto.
  Unshelve. lia.
Qed.

(* Well-typed environments, as in Figure 13 *)
Definition ρ_ok {n} (γ : attrs n) (ρ : env n) (Γ : context n) mLower γCtx := 
  forall (i : fin n), γ i <> Lazy -> LR (Γ i) (ρ i) mLower γCtx. 

Lemma ρ_ok_cons {n} q γ (ρ : env n) (Γ : context n) W A mLower γCtx :
  mLower <= n ->
  LR A W mLower γCtx -> 
  ρ_ok γ ρ Γ mLower γCtx ->
  ρ_ok (q .: γ) (W .: ρ) (ctx_insert A Γ) mLower (Strict .: γCtx).
Proof.
  unfold ρ_ok. unfold ctx_insert. intros. 
  - destruct i. 
    + specialize (H1 f H2); simpl. apply lr_ok_up; auto.
    + simpl in *. apply lr_ok_up; auto. 
Qed. 

Lemma ρ_ok_set_bot n ρ (γ : attrs n) Γ i mLower γCtx :
  ρ_ok γ ρ Γ mLower γCtx ->
  γ i = Lazy ->
  ρ_ok γ (ρ <- Absent @ i) Γ mLower γCtx.
Proof with (eauto with attributes).
  unfold ρ_ok. intros. destruct (fin_eqb i i0) eqn:h.
  + rewrite fin_eqb_eq in h. subst. congruence.
  + rewrite fin_eqb_neq in h. erewrite <-env_set_diff_index...
Qed.

(* Lazy semantic typing, as in Figure 13 *)
Definition SemVWt {n} (γ : attrs n) (Γ : context n) V (A : ValTy n) :=
  forall ρ γCtx mLower (Hnlower : mLower <= n), ρ_ok γCtx ρ Γ mLower γCtx -> 
    γCtx = pad_with Strict (down_env_until γCtx mLower Hnlower) n Hnlower -> 
    (down_env_until γCtx mLower Hnlower) γS<= (down_env_until γ mLower Hnlower) -> 
    exists W, EvalVal γ ρ V W /\ LR A W mLower γCtx.

Definition SemCWt {n} (γ : attrs n) (Γ : context n) M (B : CompTy n) :=
  forall ρ γCtx mLower (Hnlower : mLower <= n), ρ_ok γCtx ρ Γ mLower γCtx -> 
    γCtx = pad_with Strict (down_env_until γCtx mLower Hnlower) n Hnlower -> 
    (down_env_until γCtx mLower Hnlower) γS<= (down_env_until γ mLower Hnlower) -> 
    exists T, EvalComp γ ρ M T /\ LR B T mLower γCtx.

Section SemTyping.

Context {n : nat} (γ : attrs n) (Γ : context n).

(* Semantic typing rules. *)

Lemma ST_Var i A :
    A = Γ i ->
    γ = (lazyvector <- Strict @ i) ->
    SemVWt γ Γ (vVar i) A.
Proof with (eauto with attributes semantics typing).
    unfold SemVWt. intros HA Hγ ρ γCtx mLower Hnlower Hρ HPad Hγctx. subst.
    unfold ρ_ok in Hρ. 
    exists (ρ i). 
    assert (γCtx i <> Lazy). 
    eapply pad_after_down_nonzero with (i:= i) in Hγctx... 
    congruence. rewrite env_set_same_index... congruence.
    split... econstructor... eapply lr_value_not_absent...
Qed.

Lemma ST_Thunk γ' M B :
    SemCWt γ' Γ M B ->
    γ = lazyvector ->
    SemVWt γ Γ (vThunk M ) (VThunk γ' B).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros. subst.
    remember (Thunk n n γ' ρ M) as W. exists W. 
    subst. split... 
    exists n. do 8 eexists. auto.
    repeat split... rewrite <-down_env_same... intros.
    edestruct H as [T [HevalT HLRT]]...
    erewrite down_env_until_uip with (H2:=Hnlower0).
    erewrite down_env_until_uip with (H1:=Hnlower) (H2:=Hnlower0)...
    eexists. split... eapply lr_ok_rescope_down_comp...
    Unshelve. lia.
Qed.

Lemma ST_CSub γ' M B :
    SemCWt γ' Γ M B -> 
    γ γ<= γ' -> 
    SemCWt γ Γ (cSub M) B.
Proof with (eauto with semantics typing).
  unfold SemVWt, SemCWt. intros IHM Hγ ρ γCtx mLower HnLower Hρ Hpad Hγctx. 
  eapply IHM in Hρ... destruct Hρ as [T [Heval Hlr]]...
  eapply attr_vector_stricter_trans... 
  eapply down_attrs_stricter...
  eapply attr_vector_le_implies_stricter...
Qed.

Lemma ST_Force γ1 γ2 V B :
    SemVWt γ1 Γ V (VThunk γ2 B) ->
    γ = γ1 γ+ γ2 ->
    SemCWt γ Γ (cForce V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IH Hγ ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst. 
    rewrite <-down_attrs_plus in Hγctx. 
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx.
    edestruct IH as [W [HEval Hlrv]]...
    destruct Hlrv as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
    destruct HB as [Hγ [HγInner [HW HImp]]]. subst. 
    edestruct HImp as [T [HevalT HLRT]]... 
Qed.

Lemma ST_Let M M' A q B γ1 γ2 B' :
    SemCWt γ1 Γ M (CF A) ->
    SemCWt (q .: γ2) (ctx_insert A Γ) M' B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
    SemCWt γ Γ (cLet M M') B.
Proof with (eauto with attributes semantics typing).
    unfold SemCWt. intros Hwt1 Hwt2 Hγ HB ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    rewrite <-down_attrs_plus in Hγctx. simpl in *.
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
    edestruct Hwt1 as [T [HEvalComp1 HLrc1]]... 
    destruct HLrc1 as [W [HT HLRV]]. subst.
    eapply ρ_ok_cons in Hρ... 
    edestruct Hwt2 as [T [HEvalComp2 HLrc2]]...
    - repeat erewrite <-down_env_up... 
    - repeat erewrite <-down_env_up...   
    - eexists. split... eapply lr_ok_rename_down_type_and_comp with (m:=n) in HLrc2. 
      repeat rewrite <-down_env_one in HLrc2. unfold ren_env in HLrc2... lia. 
    Unshelve. lia.
Qed.

Lemma ST_Unit :
    γ = lazyvector ->
    SemVWt γ Γ vUnit VUnit.
Proof with (eauto with semantics typing).
    unfold SemVWt. intros. subst. repeat eexists...
Qed.

Lemma ST_Pair V1 V2 A1 A2 γ1 γ2 :
    SemVWt γ1 Γ V1 A1 ->
    SemVWt γ2 Γ V2 A2 ->
    γ = γ1 γ+ γ2 ->
    SemVWt γ Γ (vPair V1 V2) (VProd A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH1 IH2 Hγ ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    rewrite <-down_attrs_plus in Hγctx.
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
    edestruct IH1 as [W1 [Heval1 Hlrv1]]...
    edestruct IH2 as [W2 [Heval2 Hlrv2]]...
    eexists. eexists... simpl...
Qed.

Lemma ST_Inl V A1 A2 :
    SemVWt γ Γ V A1 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInl V) (VSum A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    edestruct IH as [W' [Heval Hlrv]]...
    repeat eexists... 
Qed.

Lemma ST_Inr V A1 A2 :
    SemVWt γ Γ V A2 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInr V) (VSum A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    edestruct IH as [W' [Heval Hlrv]]...
    repeat eexists... 
Qed.

Lemma ST_Abs q A M B B' :
  SemCWt (q .: γ) (ctx_insert A Γ) M B' ->
  B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
  (* ------------- *)
  SemCWt γ Γ (cAbs M) (CAbs q A B).
Proof with (eauto with attributes semantics typing).
    unfold SemCWt. intros IH HB ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst. simpl.
    eexists. split... econstructor.
    exists n. do 5 eexists. auto. eexists. eexists. lia. split... 
    split. rewrite <-down_env_same... intros.
    assert (well_scoped_value W n). { eapply lr_well_scoped... }
    eapply ρ_ok_cons in Hρ... 
    edestruct IH as [T [HEval HLRC]]...
    - repeat erewrite <-down_env_up... 
    - repeat erewrite <-down_env_up... 
    - eexists... unfold down_value.
      erewrite <-well_scoped_clos_down_redundant...
      split... eapply lr_ok_rename_down_type_and_comp in HLRC...
      repeat erewrite <-down_env_one in HLRC...
    Unshelve. all: auto. 
Qed.

Lemma ST_App q γ1 γ2 A M V B :
  SemCWt γ1 Γ M (CAbs q A B) -> 
  SemVWt γ2 Γ V A ->
  γ = γ1 γ+ γ2 ->
  SemCWt γ Γ (cApp M V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IHM IHV Hγ ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    repeat rewrite <-down_attrs_plus in Hγctx.
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
    edestruct IHV as [W [HevalW HlrvW]]... 
    edestruct IHM as [T [HevalT HM]]... clear IHV. clear IHM.
    destruct HM as [mOuter [mInner [γScoped [γ' [ρ' [M' [Hn [Houter [HLower [Hγ [HT HW]]]]]]]]]]]. subst.
    edestruct HW as [T' [HEvalT' HLRC']]...
Qed. 

Lemma ST_Ret V A :
    SemVWt γ Γ V A ->
    SemCWt γ Γ (cRet V) (CF A).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros.
    edestruct H as [W [HEval Hlrv]]... 
    eexists. eexists... econstructor...
Qed.

Lemma ST_Seq V M B γ1 γ2 :
    SemVWt γ1 Γ V VUnit ->
    SemCWt γ2 Γ M B ->
    γ = γ1 γ+ γ2 ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSeq V M) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros Hwt1 Hwt2 Hγ ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    rewrite <-down_attrs_plus in Hγctx.
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
    edestruct Hwt1 as [W [Heval1 Hlrv]]... simpl in Hlrv. subst. 
    edestruct Hwt2 as [T [HEval2 Hlrc]]...  
Qed.

Lemma ST_Case q1 q2 V A1 A2 M1 M2 B B1 B2 γ1 γ2 :
    SemVWt γ1 Γ V (VSum A1 A2) ->
    SemCWt (q1 .: γ2) (ctx_insert A1 Γ) M1 B1 ->
    SemCWt (q2 .: γ2) (ctx_insert A2 Γ) M2 B2 ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B1 n (Nat.le_succ_diag_r n)) ->
    B = (down_compTy_until B2 n (Nat.le_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cCase V M1 M2) B. 
Proof with (eauto with attributes semantics typing).
  unfold SemVWt, SemCWt. 
  intros IHV IHM1 IHM2 Hγ HB1 HB2 ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
  rewrite <-down_attrs_plus in Hγctx.
  eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
  edestruct IHV as [W [HEval1 HLRV1]]... simpl in HLRV1. 
  destruct HLRV1 as [W' [[HW' HLRV'] | [HW' HLRV']]].
  - subst. eapply ρ_ok_cons in Hρ... 
    edestruct IHM1 as [T [HevalT HLRC]]... 
    repeat erewrite <-down_env_up... 
    repeat erewrite <-down_env_up...
    eexists. eapply lr_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
    split... repeat rewrite <-down_env_one in HSB'. unfold ren_env in HSB'...
  - rewrite HB2. subst. eapply ρ_ok_cons in Hρ... 
    edestruct IHM2 as [T [HevalT HLRC]]... 
    repeat erewrite <-down_env_up... repeat erewrite <-down_env_up...
    eexists. eapply lr_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
    split... repeat rewrite <-down_env_one in HSB'. unfold ren_env in HSB'...
  Unshelve. all: lia.
Qed.

Lemma ST_Split q1 q2 V M A1 A2 B B' γ1 γ2 :
    SemVWt γ1 Γ V (VProd A1 A2) ->
    SemCWt (q1 .: (q2 .: γ2)) (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ)) M B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (le_succ_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSplit V M) B.
Proof with (eauto with attributes semantics typing).
    unfold SemVWt, SemCWt. 
    intros IHV IHM Hγ HB ρ γCtx mLower Hnlower Hρ Hpad Hγctx. subst.
    rewrite <-down_attrs_plus in Hγctx.
    eapply attr_vector_stricter_sum_both in Hγctx. destruct Hγctx. 
    edestruct IHV as [W [HEval1 HLRV1]]... 
    destruct HLRV1 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. 
    eapply ρ_ok_cons in Hρ...
    eapply lr_ok_up in HLRV1 as HLRVup...
    eapply ρ_ok_cons with (W:=W1) in Hρ...
    edestruct IHM as [T [HevalT HLRC]]...
    repeat erewrite <-down_env_up... repeat erewrite <-down_env_up...
    eexists. split... 
    eapply lr_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'... 
    repeat rewrite <-down_env_two in HSB'. unfold ren_env in HSB'...
    Unshelve. all: lia.
Qed.

End SemTyping.

#[export]Hint Resolve 
  ST_Var ST_Thunk ST_Unit ST_Pair ST_Inl ST_Inr ST_Abs
  ST_App ST_Force ST_Ret ST_Let ST_Split ST_Seq ST_Case 
  ST_CSub : lazy_semtyping.
