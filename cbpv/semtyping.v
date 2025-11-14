Require Export strictness.cbpv.typing strictness.cbpv.semantics.
From Hammer Require Import Tactics.
Require Import Coq.Logic.Eqdep_dec.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.
Require Import Coq.Program.Equality.

(* Logical relation for soundness, as in Figure 10 *)
Fixpoint LR {n k} (τ : Ty n k) (C : Clos k) :=
    (match τ in Ty _ k return Clos k -> Prop with
    | VUnit => fun C => C = Unit
    | VThunk γ B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (HInner : mOuter <= mInner) (Hn : mOuter <= n), 
        down_env_until γ mOuter Hn = γScoped /\
        down_env_until γInner mOuter HInner = γScoped /\
        C = Thunk mOuter mInner γScoped ρ M /\ exists T, EvalComp γInner ρ M T /\ LR B (mOuter T↓ T)
    | VProd A1 A2 => fun C => exists W1 W2,
      C = Pair W1 W2 /\ LR A1 W1 /\ LR A2 W2
    | VSum A1 A2 => fun C => exists W',
      (C = Inl W' /\ LR A1 W') \/ (C = Inr W' /\ LR A2 W')
    | CF A => fun C => exists W, C = Return W /\ LR A W
    | CAbs q A B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (Hn : mOuter <= n) (HInner : mOuter <= mInner), 
      down_env_until γInner mOuter HInner = γScoped /\
      C = Closure mOuter mInner γScoped ρ M /\
      (forall W, LR A W -> exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ) M T /\ LR B (mOuter T↓ T))
    end) C.

Lemma lr_well_scoped : forall n k (τ : Ty n k) C, 
  LR τ C -> well_scoped_clos C n.
Proof with eauto.
  induction τ; intros; simpl in *; subst; simpl in *...
  - destruct H as [mOuter [mInner [γScoped [γInner [ρ [M [HInner [Hn HB]]]]]]]].
    destruct HB as [Hγ [HW [T [HEval HLRC]]]]. subst. simpl...
  - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. split...
  - destruct H. destruct H; destruct H; subst; simpl...
  - destruct H as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hγ [HT HImp]]]]]]]]]]. 
    subst; simpl...
  - destruct H. destruct H. subst; simpl...
Qed.     

Lemma lr_value_not_absent : forall n (A : ValTy n) W,
  LR A W -> W <> Absent.
Proof with eauto.
  intros. unfold ValTy in A. dependent induction A; simpl in H; subst; try congruence.
  - destruct H as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn [HLower HB]]]]]]]]].
    decompose [and] HB. subst. congruence. 
  - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. congruence.
  - destruct H. destruct H; destruct H; subst; simpl; congruence.
Qed. 

(* Logical relation is stable under renaming and rescoping *)
Lemma lr_ok_rename : forall n k (τ : Ty n k) C m (H : m <= n), 
  (LR (down_ty_until τ m H) C -> LR τ C)
with lr_ok_rescope : forall n k (τ : Ty n k) C m (H : m <= n), 
  (LR τ C -> LR (down_ty_until τ m H) (down_clos m C)).
Proof with (eauto with semantics attributes).
  - clear lr_ok_rename. induction τ...
    + intros. destruct H0 as [mOuter [mInner [γScoped[ γInner [ρ [M [HInner [Hn HB]]]]]]]].
      destruct HB as [Hγ [HγInner [HW [T [HEval HLRC]]]]]. 
      assert (min mOuter m = mOuter) by lia. 
      erewrite down_env_twice in Hγ... subst. 
      simpl in *. exists mOuter. exists mInner. do 6 eexists. 
      split... split... 
      Unshelve. lia.
    + intros. simpl in *. destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. 
      repeat eexists... 
    + intros. sinvert H0... simpl in *. destruct H1; destruct H0; subst; eexists...
    + intros. 
      destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hγ [HT HW]]]]]]]]]]. subst.
      exists mOuter. exists mInner. do 5 eexists. lia. eexists. 
      split... split... intros.
      assert (LR (down_valTy_until τ1 m H) (mOuter W↓ W)). { 
        replace mOuter with (min m mOuter) by lia. erewrite <-down_value_twice.
        eapply lr_ok_rescope in H0. eapply IHτ1 in H0. apply lr_ok_rescope... 
      } 
      edestruct HW... destruct H2. erewrite down_value_twice in H2. 
      replace (min mOuter mOuter) with mOuter in H2 by lia.
      eapply IHτ2 in H3. eexists. split...
    +  intros. sinvert H0... destruct H1. subst. simpl... 
  - clear lr_ok_rescope. induction τ; intros; simpl in *...
    + subst... 
    + destruct H0 as [mOuter [mInner [γScoped [γInner [ρ [M [HInner [Hn HB]]]]]]]].
      destruct HB as [Hγ [HγInner [HW [T [HEval HLRC]]]]]. 
      simpl in *. remember (min mOuter m) as mMin. 
      assert (mMin <= n) by lia. assert (mMin <= mOuter) by lia.
      eapply IHτ with (m:=m) in HLRC... 
      Unshelve. all:auto. 
      rewrite down_comp_twice in HLRC. replace (min m mOuter) with mMin in HLRC by lia.
      exists mMin. exists mInner. exists (down_env_until γScoped mMin H1). exists γInner. subst. do 4 eexists.
      split. erewrite down_env_twice...
      split. rewrite <-HγInner. erewrite down_env_twice... simpl. split. f_equal.
      eapply down_env_until_uip.
      eexists. split... 
      Unshelve. all:lia.
    + intros. simpl in *. destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst.
      repeat eexists... 
    + intros. sinvert H0... simpl in *. destruct H1; destruct H0; subst; simpl; eexists...
    + destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hγ [HT HW]]]]]]]]]]. subst.
      exists (min mOuter m). exists mInner. do 5 eexists. lia. eexists. split... 
      simpl. split. f_equal. erewrite down_env_twice... intros.
      assert (LR τ1 (m W↓ W)). { apply lr_ok_rename in H0... }
      edestruct HW... destruct H2. erewrite down_value_twice in H2. 
      eexists. split...
      eapply IHτ2 with (m:=m) in H3... unfold down_comp in *.
      rewrite down_clos_twice in H3... 
      replace (min m mOuter) with (min mOuter m) in H3 by lia...
      Unshelve. all: lia.
    + intros. sinvert H0... destruct H1. subst. simpl... 
Qed.       

Lemma lrc_ok_rename_down_type_and_value : forall n (B : CompTy n) T m (H : m <= n),
  LR B T -> 
  LR (down_compTy_until B m H) (m T↓ T).
Proof. intros. apply lr_ok_rescope; eauto. Qed.

Lemma lrc_ok_rename_up_type : forall n (B : CompTy n) T m (H : m <= n), 
  LR (down_compTy_until B m H) T -> LR B T.
Proof. intros. eapply lr_ok_rename; eauto. Qed.

Lemma lrc_ok_rescope_down_comp : forall n (B : CompTy n) T m (H : m <= n), 
  LR B T -> LR B (m T↓ T). 
Proof.
  intros. eapply lrc_ok_rename_down_type_and_value in H0. 
  eapply lrc_ok_rename_up_type in H0; eauto.
  Unshelve. auto.
Qed. 

Lemma lr_ok_up : forall n k (T : Ty n k) C q, LR T C -> LR (up_Ty q T) C.
Proof with eauto.
    intros. eapply lr_ok_rename with (m:=n). erewrite <-down_ty_back...
    Unshelve. lia.
Qed.  

(* Well-typed environments, as in Figure 10 *)
Definition ρ_ok {n} (ρ : env n) (Γ : context n) := 
  forall (i : fin n), LR (Γ i) (ρ i).

Notation "Γ |= ρ" := (ρ_ok ρ Γ) (at level 80).

Lemma ρ_ok_null : null |= null.
Proof. unfold ρ_ok. intros i; contradiction. Qed.

Lemma ρ_ok_cons {n} (ρ : env n) (Γ : context n) W A :
  LR A W -> 
  Γ |= ρ ->
  ctx_insert A Γ |= W .: ρ.
Proof.
  unfold ρ_ok. unfold ctx_insert, scons. intros. 
  - destruct i. 
    + specialize (H0 f). apply lr_ok_up; eauto. 
    + apply lr_ok_up; auto. 
Qed.

(* Semantic typing, as in Figure 10 *)
Definition SemVWt {n} (γ : attrs n) (Γ : context n) V (A : ValTy n) :=
  forall ρ, Γ |= ρ -> exists W, EvalVal γ ρ V W /\ LR A W.

Definition SemCWt {n} (γ : attrs n) (Γ : context n) M (B : CompTy n) :=
  forall ρ, Γ |= ρ -> exists T, EvalComp γ ρ M T /\ LR B T.

Section SemTyping.

Context {n : nat} (γ : attrs n) (Γ : context n).

(* Semantic typing rules. *)

(* Value *)
Lemma ST_Var i A :
    A = Γ i ->
    γ = (lazyvector <- Strict @ i) ->
    SemVWt γ Γ (vVar i) A.
Proof with (eauto with semantics typing).
    unfold SemVWt. intros HA Hγ ρ H. subst.  
    specialize (H i). exists (ρ i). split...
    econstructor... eapply lr_value_not_absent... 
Qed.

Lemma ST_Unit :
    γ = lazyvector ->
    SemVWt γ Γ vUnit VUnit.
Proof with (eauto with semantics typing).
    unfold SemVWt. intros. subst. 
    exists Unit. split... split... 
Qed.

Lemma ST_Thunk γ' M B :
    SemCWt γ' Γ M B ->
    γ = lazyvector ->
    SemVWt γ Γ (vThunk M) (VThunk γ' B).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros. subst. 
    edestruct H as [T [Heval HlrcB]]... 
    remember (Thunk n n γ' ρ M) as W. exists W. 
    subst. split... exists n. repeat eexists... 
    erewrite <-down_env_same...
    apply lrc_ok_rescope_down_comp...
    Unshelve. lia.
Qed.

Lemma ST_Pair V1 V2 A1 A2 γ1 γ2 :
    SemVWt γ1 Γ V1 A1 ->
    SemVWt γ2 Γ V2 A2 ->
    γ = γ1 γ+ γ2 ->
    SemVWt γ Γ (vPair V1 V2) (VProd A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH1 IH2 Hγ ρ Hρ. subst. 
    edestruct IH1 as [W1 [Heval1 Hlrv1]]...
    edestruct IH2 as [W2 [Heval2 Hlrv2]]...
    eexists. eexists... simpl...
Qed.

Lemma ST_Inl V A1 A2 :
    SemVWt γ Γ V A1 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInl V) (VSum A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH ρ Hρ. 
    edestruct IH as [W' [Heval Hlrv]]...
    repeat eexists... 
Qed.

Lemma ST_Inr V A1 A2 :
    SemVWt γ Γ V A2 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInr V) (VSum A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH ρ Hρ. 
    edestruct IH as [W' [Heval Hlrv]]...
    repeat eexists... 
Qed.

(* computations *)

Lemma ST_Abs q A M B B' :
    SemCWt (q .: γ) (ctx_insert A Γ) M B' ->
    B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
    (* ------------- *)
    SemCWt γ Γ (cAbs M) (CAbs q A B).
Proof with (eauto with semantics typing).
    unfold SemCWt. intros IH HB ρ Hρ. subst. simpl.
    eexists. split... 
    exists n. exists n. do 5 eexists. lia. eexists. split... 
    split. f_equal. apply down_env_same. intros.
    assert (well_scoped_value W n). { eapply lr_well_scoped... }
    edestruct IH as [T [HEval HLRC]]. eapply ρ_ok_cons... 
    eexists... split... unfold down_value.
    erewrite <-well_scoped_clos_down_redundant... 
    eapply lrc_ok_rename_down_type_and_value...
    Unshelve. lia.
Qed.

Lemma ST_App γ1 γ2 q A M V B :
    SemCWt γ1 Γ M (CAbs q A B) -> 
    SemVWt γ2 Γ V A ->
    γ = γ1 γ+ γ2 ->
    SemCWt γ Γ (cApp M V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IHM IHV Hγ ρ Hρ. subst. simpl in *.
    edestruct IHV as [W [HevalW HlrvW]]... 
    edestruct IHM as [T [HevalT HM]]... clear IHV. clear IHM.
    destruct HM as[mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hγ [HT HW]]]]]]]]]]. subst. 
    edestruct HW as [T' [HEvalT' HLRC']]...
Qed.

Lemma ST_Force γ1 γ2 V B :
    SemVWt γ1 Γ V (VThunk γ2 B) ->
    γ = γ1 γ+ γ2 ->
    SemCWt γ Γ (cForce V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IH Hγ ρ Hρ. subst.
    edestruct IH as [W [HEval Hlrv]]...
    simpl in Hlrv. 
    destruct Hlrv as [mOuter [mInner [γScoped [γInner [ρ' [M [HInner [Hn HB]]]]]]]].
    destruct HB as [Hγ [HγInner [HW [T [HEval' HLRC]]]]]. subst. 
    eexists. split... 
Qed.

Lemma ST_Ret V A :
    SemVWt γ Γ V A ->
    SemCWt γ Γ (cRet V) (CF A).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros.
    edestruct H as [W [HEval Hlrv]]... 
    eexists. eexists... econstructor...
Qed.

Lemma ST_Let M M' A q B γ1 γ2 B' :
    SemCWt γ1 Γ M (CF A) ->
    SemCWt (q .: γ2) (ctx_insert A Γ) M' B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
    SemCWt γ Γ (cLet M M') B.
Proof with (eauto with semantics typing).
    unfold SemCWt. intros Hwt1 Hwt2 Hγ HB ρ Hρ. subst. 
    edestruct Hwt1 as [T [HEvalComp1 HLrc1]]... simpl in HLrc1. 
    destruct HLrc1 as [W [HT HLRV]]. subst. 
    edestruct Hwt2 as [T [HEvalComp2 HLrc2]]...
    eapply ρ_ok_cons... 
    eapply lrc_ok_rename_down_type_and_value with (m:= n) (T:= T) in HLrc2 as HSB'...
Qed.

Lemma ST_Seq V M B γ1 γ2 :
    SemVWt γ1 Γ V VUnit ->
    SemCWt γ2 Γ M B ->
    γ = γ1 γ+ γ2 ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSeq V M) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt.  intros Hwt1 Hwt2 Hγ ρ Hρ. subst. simpl in *.
    edestruct Hwt1 as [W [Heval1 Hlrv]]... subst. 
    edestruct Hwt2 as [T [HEval2 Hlrc]]...  
Qed.

Lemma ST_Case q1 q2 V A1 A2 M1 M2 B B1 B2 γ1 γ2:
    SemVWt γ1 Γ V (VSum A1 A2) ->
    SemCWt (q1 .: γ2) (ctx_insert A1 Γ) M1 B1 ->
    SemCWt (q2 .: γ2) (ctx_insert  A2 Γ) M2 B2 ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B1 n (Nat.le_succ_diag_r n)) ->
    B = (down_compTy_until B2 n (Nat.le_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cCase V M1 M2) B.
Proof with (eauto with attributes semantics typing).
  unfold SemVWt, SemCWt. intros IHV IHM1 IHM2 Hγ HB1 HB2 ρ Hρ. subst.
  edestruct IHV as [W [HEval1 HLRV1]]... simpl in HLRV1. 
  destruct HLRV1 as [W' [[HW' HLRV'] | [HW' HLRV']]].
  - subst. eapply ρ_ok_cons in Hρ... 
    edestruct IHM1 as [T [HevalT HLRC]]... eexists. 
    eapply lrc_ok_rename_down_type_and_value with (m:= n) (T:= T) in HLRC as HSB'...
  - rewrite HB2. subst. eapply ρ_ok_cons in Hρ... 
    edestruct IHM2 as [T [HevalT HLRC]]... eexists. 
    eapply lrc_ok_rename_down_type_and_value with (m:= n) (T:= T) in HLRC as HSB'...
Qed.

Lemma ST_Split q1 q2 V M A1 A2 B B' γ1 γ2 :
    SemVWt γ1 Γ V (VProd A1 A2) ->
    SemCWt (q1 .: (q2 .: γ2)) (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ)) M B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (le_succ_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSplit V M) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IHV IHM Hγ HB ρ Hρ. subst. simpl in *. 
    edestruct IHV as [W [HEval1 HLRV1]]... 
    destruct HLRV1 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. 
    eapply ρ_ok_cons in Hρ... 
    eapply ρ_ok_cons with (W:=W1) in Hρ...
    edestruct IHM as [T [HevalT HLRC]]...  
    eexists. eexists... 
    eapply lrc_ok_rename_down_type_and_value with (m:= n) (T:= T) in HLRC as HSB'... 
    eapply lr_ok_up... 
Qed.

Lemma ST_CSub γ' M B :
    SemCWt γ' Γ M B -> 
    γ γ<= γ' -> 
    SemCWt γ Γ (cSub M) B.
Proof with (eauto with semantics typing).
  unfold SemVWt, SemCWt. intros IHM Hγ ρ Hρ. 
  eapply IHM in Hρ. destruct Hρ as [T [Heval Hlr]]...
Qed.

End SemTyping.

#[export]Hint Resolve 
  ST_Var ST_Thunk ST_Unit ST_Pair ST_Inl ST_Inr ST_Abs
  ST_App ST_Force ST_Ret ST_Let ST_Split ST_Seq ST_Case 
  ST_CSub : semtyping.