Require Export strictness.cbpv.typing strictness.cbpv.semantics.
From Hammer Require Import Tactics.
Require Import Coq.Program.Equality.
Require Import Coq.Logic.Eqdep_dec.
Require Import Coq.Arith.Peano_dec.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.

Definition non_func {n} (B : CompTy n) :=
  forall q A B', B <> CAbs q A B'.

Lemma non_func_up_down : forall n (B : CompTy n) m H, 
  non_func (down_ty_until B m H) <-> non_func B.
Proof.
  intros. unfold non_func. split; intros; intros contra; subst; simpl in *.
  specialize (H0 q (down_ty_until A m H) (down_ty_until B' m H)). congruence.
  unfold CompTy in B.
  dependent destruction B; try congruence. simpl in *. congruence. 
Qed.

Lemma non_func_dec {n} : forall (B : CompTy n), {non_func B} + {~ non_func B}.
Proof.
  intros. unfold CompTy in B. dependent destruction B; unfold non_func.
  - right. intros contra. specialize (contra q B1 B2). congruence.
  - left. intros. congruence.
Qed.  

(* Strict Logical Relation M, in Figure 15 *)
Definition LRM {n} (B : Ty n CompFlag)
  (LR_maybe : Ty n CompFlag -> Clos CompFlag -> forall m,fin m -> Prop) 
  (LR_no : Ty n CompFlag -> Clos CompFlag -> forall m,fin m -> Prop) 
 mInner (γ : attrs mInner) mOuter mLower x (Hnlower : mLower <= mInner) ρ M :=
  ((down_env_until γ mLower Hnlower) x = Strict -> 
    (non_func B -> EvalCompFail ρ M) /\ 
    (~ non_func B -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ 
      LR_no B (mOuter T↓ T) mLower x)) /\
  ((down_env_until γ mLower Hnlower) x <> Strict -> 
    EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_maybe B (mOuter T↓ T) mLower x).

(* Strict Logical Relations W and T, in Figure 15 *)
Fixpoint LR_maybe {n k} (τ : Ty n k) (C : Clos k) mLower (x : fin mLower) :=
    (match τ in Ty _ k return Clos k -> Prop with
    | VUnit => fun C => C = Unit
    | VThunk γ B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (HInner : mOuter <= mInner) 
        (Hn : mOuter <= n) (HLower : mLower <= mOuter) (Hnlower : mLower <= mInner), 
        down_env_until γ mOuter Hn = γScoped /\
        down_env_until γInner mOuter HInner = γScoped /\
        C = Thunk mOuter mInner γScoped ρ M /\ 
        LRM B LR_maybe LR_no mInner γInner mOuter mLower x Hnlower ρ M 
    | VProd A1 A2 => fun C => exists W1 W2,
      C = Pair W1 W2 /\ LR_maybe A1 W1 mLower x /\ LR_maybe A2 W2 mLower x
    | VSum A1 A2 => fun C => exists W',
      (C = Inl W' /\ LR_maybe A1 W' mLower x) \/ (C = Inr W' /\ LR_maybe A2 W' mLower x)
    | CF A => fun C => exists W, C = Return W /\ LR_maybe A W mLower x
    | CAbs q A B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (Hn : mOuter <= n) 
        (HInner : mOuter <= mInner) (HLower : mLower <= mOuter) (Hnlower : mLower <= mInner), 
      down_env_until γInner mOuter HInner = γScoped /\
      C = Closure mOuter mInner γScoped ρ M /\
      (forall W, LR_maybe A W mLower x -> 
        EvalCompFail ((mOuter W↓ W) .: ρ) M \/ 
        exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ) M T /\ LR_maybe B (mOuter T↓ T) mLower x)
    end) C
(* Strict Logical Relation F, in Figure 15 *)
with LR_no {n k} (τ : Ty n k) (C : Clos k) mLower (x : fin mLower) :=
    (match τ in Ty _ k return Clos k -> Prop with
    | CAbs q A B => fun C =>
      exists mOuter mInner γScoped γInner ρ M (Hn : mOuter <= n) (HInner : mOuter <= mInner)
        (HLower : mLower <= mOuter) (Hnlower : mLower <= mInner), 
      down_env_until γInner mOuter HInner = γScoped /\
      C = Closure mOuter mInner γScoped ρ M /\
      (forall W, LR_maybe A W mLower x -> 
        (non_func B -> EvalCompFail ((mOuter W↓ W) .: ρ) M) /\
        (~ non_func B -> EvalCompFail ((mOuter W↓ W) .: ρ) M \/
            exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ) M T /\ LR_no B (mOuter T↓ T) mLower x))
    | _ => fun C => False
    end) C.

Lemma lr_no_maybe : forall n k (B : Ty n k) C mLower x,
    LR_no B C mLower x ->
    LR_maybe B C mLower x.
Proof.
    intros. induction B; simpl in *; try contradiction.
    destruct H as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HImp]]]]]]]]]]]]. 
    subst. exists mOuter. exists mInner. do 5 eexists. lia. do 2 eexists. lia. eexists. lia.
    split; eauto. split; eauto. intros. 
    eapply HImp in H. destruct H. clear HImp.
    destruct (non_func_dec B2) as [HB | HB]; eauto.
    eapply H0 in HB. destruct HB; eauto.
    right. destruct H1 as [T [HEval HLr]].
    eexists. split; eauto.
Qed.  

Lemma lr_maybe_well_scoped : forall n k (τ : Ty n k) C mLower x, 
    LR_maybe τ C mLower x -> well_scoped_clos C n.
Proof with eauto.
    induction τ; intros; simpl in *; subst; simpl in *...
    - destruct H as [mOuter [mInner [γScoped [γInner [ρ [M [HInner [Hn [HLower [Hnlower HB]]]]]]]]]].
      destruct HB as [Hγ [HW [T [HEval HLRC]]]]. subst. simpl...
    - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. split...
    - destruct H. destruct H; destruct H; subst; simpl...
    - destruct H as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HImp]]]]]]]]]]]]. 
        subst; simpl...
    - destruct H. destruct H. subst; simpl...
Qed.     
  
Lemma lr_maybe_not_absent : forall n (A : ValTy n) W mLower x,
  LR_maybe A W mLower x -> W <> Absent.
Proof with eauto.
  intros. unfold ValTy in A. dependent induction A; simpl in H; subst; try congruence.
  - destruct H as [mOuter [mInner [γScoped [γInner [ρ [M [HInner [Hn [HLower [Hnlower HB]]]]]]]]]].
    destruct HB as [Hγ [HW [T [HEval HLRC]]]]. subst. simpl... congruence.
  - destruct H as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. congruence.
  - destruct H. destruct H; destruct H; subst; simpl; congruence.
Qed. 

(* Logical relations are stable under renaming and rescoping *)
Lemma lr_maybe_ok_rename : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) x, 
  (LR_maybe (down_ty_until τ m H) C mLower x -> LR_maybe τ C mLower x)
with lr_maybe_ok_rescope : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) x, 
  (LR_maybe τ C mLower x -> LR_maybe (down_ty_until τ m H) (down_clos m C) mLower x)
with lr_no_ok_rename : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) x, 
  (LR_no (down_ty_until τ m H) C mLower x -> LR_no τ C mLower x)
with lr_no_ok_rescope : forall n k (τ : Ty n k) C m (H : m <= n) mLower (Hm : mLower <= m) x, 
  (LR_no τ C mLower x -> LR_no (down_ty_until τ m H) (down_clos m C) mLower x).
Proof with (eauto with semantics attributes).
  - clear lr_maybe_ok_rename. induction τ...
    + intros. destruct H0 as [mOuter [mInner [γScoped [ γInner [ρ [M [HInner [Hn [Hlower [HnLower HB]]]]]]]]]].
      destruct HB as [Hγ [HγInner [HW [Hone Hother]]]]. 
      assert (min mOuter m = mOuter) by lia. 
      assert (mOuter <= n) as Houter by lia.
      rewrite down_env_twice with (H':=Houter) in Hγ... subst. 
      simpl in *. exists mOuter. exists mInner. do 4 eexists. 
      exists HInner. exists Houter. exists Hlower. exists HnLower. 
      split... split... split... 
      split; intros.
      * rewrite non_func_up_down in Hone.
        specialize (Hone H1).
        split; intros...
        eapply Hone... eapply Hone in H2. destruct H2...
        right. destruct H2 as [T [Heval Hlr]]...
      * eapply Hother in H1. edestruct H1... right.
        destruct H2, H2. eexists. split...
    + intros. simpl in *. destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. 
      repeat eexists... 
    + intros. sinvert H0... simpl in *. destruct H1; destruct H0; subst; eexists...
    + intros. 
      destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HW]]]]]]]]]]]]. subst.
      exists mOuter. exists mInner. do 5 eexists. lia. eexists. eexists. lia. eexists. lia.
      split... split... intros.
      assert (LR_maybe (down_valTy_until τ1 m H) (mOuter W↓ W) mLower x). { 
        replace mOuter with (min m mOuter) by lia. erewrite <-down_value_twice.
        assert (mOuter <= n) by lia. 
        eapply lr_maybe_ok_rescope with (m:=mOuter) (H:=H1) in H0. 
        eapply IHτ1 in H0. apply lr_maybe_ok_rescope... all:lia.
      }
      eapply HW in H1.
      erewrite down_value_twice in H1. replace (min mOuter mOuter) with mOuter in H1 by lia...
      destruct H1... destruct H1 as [T [HevalT HlrT]].
      right. eexists. split...
    + intros. sinvert H0... destruct H1. subst. simpl... 
  - clear lr_maybe_ok_rescope. induction τ; intros; simpl in *...
    + subst... 
    + destruct H0 as [mOuter [mInner [γScoped [ γInner [ρ [M [HInner [Hn [HLower [HnLower HB]]]]]]]]]].
      destruct HB as [Hγ [HγInner [HW [Hone Hother]]]]. 
      simpl in *. remember (min mOuter m) as mMin. 
      assert (mMin <= n) by lia. assert (mMin <= mOuter) by lia.
      exists mMin. exists mInner. exists (down_env_until γScoped mMin H1). exists γInner. 
      subst. do 5 eexists. lia. eexists. 
      split. erewrite down_env_twice... split. erewrite down_env_twice...  
      eapply down_env_smaller... split. simpl. f_equal...
      split; intros.
      * clear Hother. rewrite non_func_up_down... split; intros.
        eapply Hone... eapply Hone in H3...
        destruct H3...  right. destruct H3 as [T [Heval Hlr]]...
        eexists. split...
        replace (min mOuter m) with (min m mOuter) by lia. unfold down_comp.
        erewrite <-down_clos_twice... 
      * eapply Hother in H2. destruct H2...
        right. destruct H2, H2. eexists. split... unfold down_comp.
        replace (min mOuter m) with (min m mOuter) by lia.
        erewrite <-down_clos_twice... 
      Unshelve. all:lia. 
    + intros. simpl in *. destruct H0 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst.
      repeat eexists... 
    + intros. sinvert H0... simpl in *. destruct H1; destruct H0; subst; simpl; eexists...
    + destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HW]]]]]]]]]]]]. 
      subst.
      exists (min mOuter m). exists mInner. do 5 eexists. lia. eexists. eexists. lia. eexists. lia. split...
      simpl. split. f_equal. erewrite down_env_twice... intros.
      assert (LR_maybe τ1 (m W↓ W) mLower x). { apply lr_maybe_ok_rename in H0... }
      eapply HW in H1.
      destruct H1. erewrite down_value_twice in H1... 
      destruct H1 as [T [HEval Hlr]].
      right. 
      erewrite down_value_twice in HEval... eexists. split...
      unfold down_comp in *.
      replace (min mOuter m) with (min m mOuter) by lia.
      erewrite <-down_clos_twice... 
    + intros. sinvert H0... destruct H1. subst. simpl...
  - clear lr_no_ok_rename. induction τ...
    intros. simpl in *. 
    destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HW]]]]]]]]]]]].
    subst. 
    exists mOuter. exists mInner. do 5 eexists. lia. eexists. eexists. lia. eexists. lia. 
    split... split... intros.
    assert (LR_maybe (down_valTy_until τ1 m H) (mOuter W↓ W) mLower x). { 
        replace mOuter with (min m mOuter) by lia. erewrite <-down_value_twice.
        assert (mOuter <= n) by lia. 
        eapply lr_maybe_ok_rescope with (m:=mOuter) (H:=H1) in H0. 
        eapply lr_maybe_ok_rename in H0. apply lr_maybe_ok_rescope... all:lia.
    }
    eapply HW in H1. clear HW. 
    erewrite down_value_twice in H1. replace (min mOuter mOuter) with mOuter in H1 by lia...
    rewrite non_func_up_down in H1. destruct H1. split; intros...
    eapply H2 in H3. destruct H3...
    destruct H3 as [T [HevalT HlrT]]. right.
    eexists. split...
  - clear lr_no_ok_rescope. induction τ...
    intros. simpl in *. 
    destruct H0 as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [Hnlower [Hγ [HT HW]]]]]]]]]]]].
    subst. 
    exists (min mOuter m). exists mInner. do 5 eexists. lia. eexists. eexists. lia. eexists. lia. split...
    simpl. split. f_equal. erewrite down_env_twice... intros.
    assert (LR_maybe τ1 (m W↓ W) mLower x). { apply lr_maybe_ok_rename in H0... }
    eapply HW in H1. clear HW. erewrite down_value_twice in H1... 
    rewrite non_func_up_down. destruct H1. split; intros...
    eapply H2 in H3. destruct H3...
    destruct H3 as [T [HevalT HlrT]]. right.
    eexists. split...
    unfold down_comp in *.
    replace (min mOuter m) with (min m mOuter) by lia.
    erewrite <-down_clos_twice... 
    Unshelve. all: lia.
Qed.

Lemma lr_maybe_ok_rename_down_type_and_comp : forall n (B : CompTy n) T m (H : m <= n) mLower x,
  mLower <= m ->
  LR_maybe B T mLower x -> 
  LR_maybe (down_compTy_until B m H) (m T↓ T) mLower x.
Proof. intros. apply lr_maybe_ok_rescope; eauto. Qed.

Lemma lr_no_ok_rename_down_type_and_comp : forall n (B : CompTy n) T m (H : m <= n) mLower x,
    mLower <= m ->
    LR_no B T mLower x -> 
    LR_no (down_compTy_until B m H) (m T↓ T) mLower x.
Proof. intros. apply lr_no_ok_rescope; eauto. Qed.

Lemma lr_maybe_ok_rename_up_type : forall n k (τ : Ty n k) C m (H : m <= n) mLower x, 
  mLower <= m ->
  LR_maybe (down_ty_until τ m H) C mLower x -> 
  LR_maybe τ C mLower x.
Proof. intros. eapply lr_maybe_ok_rename; eauto. Qed.

Lemma lr_maybe_ok_rescope_down_comp : forall n (B : CompTy n) T m (H : m <= n) mLower x,
  mLower <= m ->
  LR_maybe B T mLower x -> 
  LR_maybe B (m T↓ T) mLower x.
Proof.  
  intros. eapply lr_maybe_ok_rename_down_type_and_comp in H1. 
  eapply lr_maybe_ok_rename_up_type in H1; eauto.
  Unshelve. all: auto.
Qed. 

Lemma lr_no_ok_rename_up_type : forall n k (τ : Ty n k) C m (H : m <= n) mLower x, 
  mLower <= m ->
  LR_no (down_ty_until τ m H) C mLower x -> 
  LR_no τ C mLower x.
Proof. intros. eapply lr_no_ok_rename; eauto. Qed.

Lemma lr_no_ok_rescope_down_comp : forall n (B : CompTy n) T m (H : m <= n) mLower x,
  mLower <= m ->
  LR_no B T mLower x -> 
  LR_no B (m T↓ T) mLower x.
Proof.  
  intros. eapply lr_no_ok_rename_down_type_and_comp in H1. 
  eapply lr_no_ok_rename_up_type in H1; eauto.
  Unshelve. all: auto.
Qed. 

Lemma lr_maybe_ok_up : forall n k (τ : Ty n k) (A : ValTy n) C q mLower x,
  mLower <= n ->
  LR_maybe τ C mLower x -> 
  LR_maybe (up_Ty q τ) C mLower x.
Proof.
  intros. eapply lr_maybe_ok_rename_up_type with (m:=n). lia. rewrite <-down_ty_back. 
  repeat erewrite <-down_env_one. unfold ren_env; eauto.
  Unshelve. lia.
Qed.

(* Environment well typed, but value definitely missing, as in Figure 16 *)
Definition ρ_not_ok {n} γ (ρ : env n) (Γ : context n) mLower (x : fin mLower) (Hnlower : mLower <= n) := 
    (down_env_until γ mLower Hnlower) x = Strict /\ 
    (down_env_until ρ mLower Hnlower) x = Absent /\ 
    (forall (j : fin n), j <> up_fin_until n Hnlower x -> LR_maybe (Γ j) (ρ j) mLower x). 
  
Lemma ρ_not_ok_cons {n} q γ (ρ : env n) Γ W A mLower x HnLower :
    mLower <= n ->
    LR_maybe A W mLower x -> 
    ρ_not_ok γ ρ Γ mLower x HnLower ->
    ρ_not_ok (q .: γ) (W .: ρ) (ctx_insert A Γ) mLower x (le_S mLower n HnLower).
Proof.
    unfold ρ_not_ok. intros.
    destruct H1, H2. 
    split. erewrite <-down_env_up; eauto.
    split. erewrite <-down_env_up; eauto.
    intros. destruct j; simpl in *; auto.
    - unfold up_valTy. erewrite <-up_fin_until_s with (H:=HnLower) in H4.
      eapply lr_maybe_ok_up; eauto. eapply H3. intros contra.
      subst. congruence.
    - unfold up_valTy. eapply lr_maybe_ok_up; eauto. 
Qed. 
  
Lemma ρ_not_lazyvector {n} (ρ : env n) (Γ : context n) mLower x Hnlower :
   ~ (ρ_not_ok lazyvector ρ Γ mLower x Hnlower).
Proof.
    intros contra. destruct contra, H0. 
    rewrite <-down_lazyvector in H.
    unfold lazyvector in H. congruence.  
Qed.

Lemma ρ_not_ok_le {n} (ρ : env n) (Γ : context n) γ γ' mLower x Hnlower :
    ρ_not_ok γ ρ Γ mLower x Hnlower ->
    γ γ<= γ' ->
    ρ_not_ok γ' ρ Γ mLower x Hnlower.
Proof with (eauto).
    intros. destruct H, H1. repeat split... 
    eapply down_attrs_le with (m:=mLower) in H0. unfold attr_vector_le in H0.
    specialize (H0 x). erewrite H in H0. eapply attr_le_strict in H0...
Qed. 
  
(* Environment well typed, but value possibly missing, as in Figure 16 *)
Definition ρ_maybe_ok {n} γ (ρ : env n) (Γ : context n) mLower (x : fin mLower) (Hnlower : mLower <= n) := 
    (down_env_until γ mLower Hnlower) x <> Strict /\ 
    (down_env_until ρ mLower Hnlower) x = Absent /\ 
    (forall (j : fin n), j <> up_fin_until n Hnlower x -> LR_maybe (Γ j) (ρ j) mLower x). 
  
Lemma ρ_maybe_ok_cons {n} q γ (ρ : env n) Γ W A mLower x HnLower :
    mLower <= n ->
    LR_maybe A W mLower x -> 
    ρ_maybe_ok γ ρ Γ mLower x HnLower ->
    ρ_maybe_ok (q .: γ) (W .: ρ) (ctx_insert A Γ) mLower x (le_S mLower n HnLower).
Proof.
    unfold ρ_maybe_ok. intros.
    destruct H1, H2. 
    split. erewrite <-down_env_up; eauto.
    split. erewrite <-down_env_up; eauto.
    intros. destruct j; simpl in *; auto.
    - unfold up_valTy. erewrite <-up_fin_until_s with (H:=HnLower) in H4.
      eapply lr_maybe_ok_up; eauto. eapply H3. intros contra.
      subst. congruence.
    - unfold up_valTy. eapply lr_maybe_ok_up; eauto. 
Qed.
  
Lemma ρ_maybe_ok_plus {n} γ1 γ2 (ρ : env n)(Γ : context n) mLower x Hnlower :
    ρ_maybe_ok (γ1 γ+ γ2) ρ Γ mLower x Hnlower ->
    ρ_maybe_ok γ1 ρ Γ mLower x Hnlower /\ ρ_maybe_ok γ2 ρ Γ mLower x Hnlower.
    Proof with (eauto).
    unfold ρ_maybe_ok. intros. 
    destruct H, H0.
    rewrite <-down_attrs_plus in H.
    unfold attr_vector_add in H. 
    destruct (down_env_until γ1 mLower Hnlower x) eqn:h1, 
        (down_env_until γ2 mLower Hnlower x) eqn:h2; simpl in *; try congruence...
    - split... 
    - split... split... congruence.
    - split... split... congruence.
    - split...  
Qed. 
  
Lemma ρ_not_ok_or {n} γ1 γ2 (ρ : env n)(Γ : context n) mLower x Hnlower :
    ρ_not_ok (γ1 γ+ γ2) ρ Γ mLower x Hnlower ->
    (ρ_not_ok γ1 ρ Γ mLower x Hnlower /\ 
      (ρ_not_ok γ2 ρ Γ mLower x Hnlower \/ ρ_maybe_ok γ2 ρ Γ mLower x Hnlower)) \/
    (ρ_not_ok γ2 ρ Γ mLower x Hnlower /\ ρ_maybe_ok γ1 ρ Γ mLower x Hnlower).
Proof with (eauto).
    unfold ρ_not_ok, ρ_maybe_ok. intros. 
    destruct H, H0.
    rewrite <-down_attrs_plus in H.
    unfold attr_vector_add in H. 
    destruct (down_env_until γ1 mLower Hnlower x ) eqn:h1, 
      (down_env_until γ2 mLower Hnlower x) eqn:h2; simpl in *; try congruence...
    - right. split... split... congruence. 
    - left. split... right. split... congruence.
    - left. split...
    - left. split... right. split... congruence.
    - right. split... split... congruence.  
Qed. 
  
Lemma ρ_maybe_ok_le {n} (ρ : env n) (Γ : context n) γ γ' mLower x Hnlower :
    ρ_maybe_ok γ ρ Γ mLower x Hnlower ->
    γ γ<= γ' ->
    ρ_not_ok γ' ρ Γ mLower x Hnlower \/ ρ_maybe_ok γ' ρ Γ mLower x Hnlower.
Proof with (eauto).
    intros. destruct H, H1. 
    eapply down_attrs_le with (m:=mLower) (H:=Hnlower) in H0. unfold attr_vector_le in H0.
    specialize (H0 x). 
    destruct (down_env_until γ mLower Hnlower x) eqn:h, 
        (down_env_until γ' mLower Hnlower x) eqn:h'; simpl in *; try contradiction; try congruence.
    - right. split... congruence.
    - right. split... congruence.
    - left. split... 
    - right. split... congruence.     
Qed. 
  
(* Strict semantic typing, as in Figure 16 *)
Definition SemVWt {n} (γ : attrs n) (Γ : context n) V (A : ValTy n) :=
    forall ρ mLower x (Hnlower : mLower <= n),
        (ρ_not_ok γ ρ Γ mLower x Hnlower -> EvalValFail ρ V) /\
        (ρ_maybe_ok γ ρ Γ mLower x Hnlower -> 
          EvalValFail ρ V \/ exists W, EvalVal γ ρ V W /\ LR_maybe A W mLower x).

Definition SemCWt {n} (γ : attrs n) (Γ : context n) M (B : CompTy n) :=
    forall ρ mLower x (Hnlower : mLower <= n),
        (ρ_not_ok γ ρ Γ mLower x Hnlower -> 
            (non_func B -> EvalCompFail ρ M) /\ 
            (~ non_func B -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_no B T mLower x)) /\
        (ρ_maybe_ok γ ρ Γ mLower x Hnlower -> 
            EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_maybe B T mLower x).

Section SemTyping.

Context {n : nat} (γ : attrs n) (Γ : context n).

Lemma ST_Var i A :
    A = Γ i ->
    γ = (lazyvector <- Strict @ i) ->
    SemVWt γ Γ (vVar i) A.
Proof with (eauto with semantics typing).
    unfold SemVWt. intros HA Hγ ρ mLower x Hnlower. subst.
    split; intros...
    - eapply var_fail...
      unfold ρ_not_ok, env_set in H. destruct H. destruct H0.
      unfold lazyvector in H. rewrite <-down_env_elem in H.
      destruct (fin_eqb i (up_fin_until n Hnlower x)) eqn:h; try congruence.
      rewrite fin_eqb_eq in h. subst.
      rewrite <-down_env_elem in H0...
    - right. unfold ρ_maybe_ok, env_set in H. destruct H, H0. 
      unfold lazyvector in H. rewrite <-down_env_elem in H.
      destruct (fin_eqb i (up_fin_until n Hnlower x)) eqn:h; try congruence.
      rewrite fin_eqb_neq in h...
      eexists. split... econstructor... eapply lr_maybe_not_absent... 
Qed.

Lemma ST_Unit :
    γ = lazyvector ->
    SemVWt γ Γ vUnit VUnit.
Proof with (eauto with semantics typing).
    unfold SemVWt. intros. subst. split; intros.
    eapply ρ_not_lazyvector in H. contradiction.
    right. exists Unit. split... simpl... 
Qed.

Lemma ST_Thunk γ' M B :
    SemCWt γ' Γ M B ->
    γ = lazyvector ->
    SemVWt γ Γ (vThunk M) (VThunk γ' B).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IH Hγ ρ mLower x HnLower. 
    subst. split; intros Hρ. 
    - eapply ρ_not_lazyvector in Hρ. contradiction.
    - right. remember (Thunk n n γ' ρ M) as W. exists W. 
      subst. split... exists n. exists n. do 7 eexists. lia. eexists.
      split... split... split. erewrite <-down_env_same...
      specialize (IH ρ mLower x HnLower). destruct IH.
      split; intros.
      + split; intros. 
        * eapply H... clear H. clear H0. 
          unfold ρ_not_ok, ρ_maybe_ok in *... 
          destruct Hρ as [Hz [Hbot Hlr]]...
        * eapply H in H2. destruct H2...
          destruct H2 as [T [HT Hlr]].
          right. eexists. split... apply lr_no_ok_rescope_down_comp...
          unfold ρ_not_ok, ρ_maybe_ok in *... 
          destruct Hρ as [Hz [Hbot Hlr]]...
      + edestruct H0... 
        unfold ρ_not_ok, ρ_maybe_ok in *... 
        destruct Hρ... right.
        destruct H2 as [T [HevalT Hlr]].
        eexists. split...
        apply lr_maybe_ok_rescope_down_comp...
        Unshelve. lia. 
Qed.

Lemma ST_Pair V1 V2 A1 A2 γ1 γ2 :
    SemVWt γ1 Γ V1 A1 ->
    SemVWt γ2 Γ V2 A2 ->
    γ = γ1 γ+ γ2 ->
    SemVWt γ Γ (vPair V1 V2) (VProd A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH1 IH2 Hγ ρ mLower x Hnlower. 
    subst. split; intros Hρ. 
    - eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H. 
      + eapply IH1 in H...
      + destruct H.
        eapply IH1 in H0. 
        eapply IH2 in H. destruct H0...
        destruct H0 as [W [Heval Hlr]]...
    - eapply ρ_maybe_ok_plus in Hρ. destruct Hρ.
      eapply IH1 in H. eapply IH2 in H0. 
      destruct H, H0...
      + destruct H as [W [HevalW Hlr]]...
      + destruct H as [W1 [HevalW1 Hlr1]]...
        destruct H0 as [W2 [HevalW2 Hlr2]]...
        right. eexists... split... simpl...
Qed.

Lemma ST_CSub γ' M B :
    SemCWt γ' Γ M B -> 
    γ γ<= γ' -> 
    SemCWt γ Γ (cSub M) B.
Proof with (eauto with semantics typing).
  unfold SemVWt, SemCWt. intros IHM Hγ ρ mLower x Hnlower.
  subst. split; intros Hρ.
  - split; intros.
    eapply sub_fail... 
    eapply ρ_not_ok_le in Hρ...
    eapply IHM...
    eapply ρ_not_ok_le in Hρ...
    eapply IHM in H... destruct H... destruct H, H.
    right. eexists. split...
  - eapply ρ_maybe_ok_le in Hρ... destruct Hρ. 
    eapply IHM in H. destruct H.
    destruct (non_func_dec B)... 
    eapply H0 in n0. destruct n0...
    destruct H1 as [W [HEval Hlr]]...
    right. eexists. split... eapply lr_no_maybe...
    eapply IHM in H... destruct H... 
    destruct H as [T [Heval Hlr]]...
Qed.

Lemma ST_Force γ1 γ2 V B :
    SemVWt γ1 Γ V (VThunk γ2 B) ->
    γ = γ1 γ+ γ2 ->
    SemCWt γ Γ (cForce V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IH Hγ ρ mLower x Hnlower. subst.
    split; intros Hρ.
    - eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H. split; intros.
        + eapply force_fail. eapply IH...
        + left. eapply force_fail. eapply IH...
        + destruct H. eapply IH in H0. destruct H0... 
          destruct H0 as [W [HEval Hlr]].
          destruct Hlr as [mOuter [mInner [γScoped [ γInner [ρ' [M [HInner [Hn [Hlower [HnLower HB]]]]]]]]]].
          destruct HB as [Hγ [HγInner [HW [Hone Hother]]]]. subst. split; intros.
          * eapply force_thunk_fail...
            eapply Hone... eapply down_env_smaller with (m':=mLower) in HγInner.
            erewrite HγInner. destruct H... lia. 
          * eapply Hone in H0. 
            destruct H0...
            destruct H0 as [T [HevalT Hlr]].
            right.  eexists. split...
            eapply down_env_smaller with (m':=mLower) in HγInner. 
            erewrite HγInner. destruct H... lia. 
    - eapply ρ_maybe_ok_plus in Hρ. destruct Hρ.
        eapply IH in H. destruct H...
        destruct H as [W [HEval Hlr]].
        destruct Hlr as [mOuter [mInner [γScoped [ γInner [ρ' [M [HInner [Hn [Hlower [HnLower HB]]]]]]]]]].
        destruct HB as [Hγ [HγInner [HW [Hone Hother]]]]. subst.
        destruct H0. destruct H0.
        eapply down_env_smaller with (m':=mLower) in HγInner as HγLower. 2:lia. 
        erewrite <-HγLower in H. 
        erewrite down_env_until_uip in H... eapply Hother in H. destruct H...
        destruct H as [T [HEvalT HlrT]]. right.
        eexists. split...
        Unshelve. lia.
Qed.

Lemma ST_App γ1 γ2 q A M V B :
    SemCWt γ1 Γ M (CAbs q A B) -> 
    SemVWt γ2 Γ V A ->
    γ = γ1 γ+ γ2 ->
    SemCWt γ Γ (cApp M V) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IHM IHV Hγ ρ mLower x Hnlower. subst. simpl in *.
    split; intros Hρ. eapply ρ_not_ok_or in Hρ. split; intros. 
    (* return is not a function, env is not ok *) 
    - destruct Hρ. 
      (* env not ok in computation of closure *)
      + destruct H0. eapply IHM in H0 as H'. clear IHM. destruct H'. clear H2. 
        destruct H3... unfold non_func. intros contra. specialize (contra q A B). congruence.
        destruct H2 as [T [HEvalT HLrT]]. 
        destruct HLrT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hlower [HnLower [Hγ [HT HW]]]]]]]]]]]]. 
        subst. destruct H1; eapply IHV in H1... destruct H1... clear IHV.
        destruct H1 as [W [HevalW HlrvW]]...
        eapply HW in HlrvW... clear HW. destruct HlrvW...
      (* env maybe ok in computation of closure *)
      + destruct H0. eapply IHV in H0. eapply IHM in H1.
        clear IHV. clear IHM. destruct H1...   
        destruct H1 as [T [HEvalT HLrT]]. 
        destruct HLrT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [HnLower [Hγ [HT HW]]]]]]]]]]]].
        subst... 
    (* return is a function, env is not ok *)
    - destruct Hρ.  
        (* env not ok in computation of closure *)
        + destruct H0.  eapply IHM in H0 as H'. clear IHM. destruct H'. clear H2.  
          destruct H3... unfold non_func. intros contra. specialize (contra q A B). congruence.
          destruct H2 as [T [HEvalT HLrT]]. 
          destruct HLrT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [HnLower [Hγ [HT HW]]]]]]]]]]]].
          subst. destruct H1; eapply IHV in H1... destruct H1... clear IHV.
          destruct H1 as [W [HevalW HlrvW]]...
          eapply HW in HlrvW... clear HW. destruct HlrvW...
          eapply H2 in H. destruct H... right. destruct H as [T [HEvalt Hlrt]].
          eexists. split...
        (* env maybe ok in computation of closure *)
        + destruct H0. eapply IHV in H0. eapply IHM in H1.
          clear IHV. clear IHM. destruct H1...   
          destruct H1 as [T [HEvalT HLrT]]. 
          destruct HLrT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [HnLower [Hγ [HT HW]]]]]]]]]]]].
          subst. left... 
    (* env is maybe okay *)
    - eapply ρ_maybe_ok_plus in Hρ. destruct Hρ.
      eapply IHM in H. eapply IHV in H0. clear IHM. clear IHV.
      destruct H...
      destruct H as [T [HEvalT HLrT]]. 
      destruct HLrT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [HLower [HnLower [Hγ [HT HW]]]]]]]]]]]].
      subst. destruct H0... destruct H as [W [HEvalW HlrW]]. 
      eapply HW in HlrW. destruct HlrW... 
      destruct H as [T' [HevalT' HlrT']]. right.
      eexists. split...
Qed.

Lemma ST_Abs q A M B B' :
    SemCWt (q .: γ) (ctx_insert A Γ) M B' ->
    B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
    (* ------------- *)
    SemCWt γ Γ (cAbs M) (CAbs q A B).
Proof with (eauto with semantics typing).
    unfold SemCWt. intros IH HB ρ mLower x Hnlower. 
    split; intros Hρ. split; intros.
    specialize (H q A B). congruence. 
    - right. subst.
      eexists. split... 
      exists n. exists n. do 5 eexists. lia. eexists. eexists. lia. eexists. lia. split...
      split. f_equal. apply down_env_same. intros.
      assert (well_scoped_clos W n). { eapply lr_maybe_well_scoped... }
      eapply ρ_not_ok_cons in Hρ... 
      eapply IH in Hρ. destruct Hρ.
      unfold down_value. erewrite <-well_scoped_clos_down_redundant...
      unfold down_compTy_until. erewrite non_func_up_down.
      split; intros...
      eapply H3 in H4. destruct H4... right.
      destruct H4 as [T [HevalT HlrT]]. eexists. split...
      eapply lr_no_ok_rename_down_type_and_comp... 
    - right. subst. eexists. split... 
      exists n. exists n. do 5 eexists. lia. eexists. eexists. lia. eexists. lia. split... 
      split. f_equal. apply down_env_same. intros.
      assert (well_scoped_clos W n). { eapply lr_maybe_well_scoped... }
      eapply ρ_maybe_ok_cons in Hρ... eapply IH in Hρ as Hρ'. 
      unfold down_value. erewrite <-well_scoped_clos_down_redundant... 
      destruct Hρ'... right. destruct H1, H1. eexists. split...
      eapply lr_maybe_ok_rename_down_type_and_comp...
      Unshelve. lia. lia.
Qed.

Lemma ST_Let M M' A q B γ1 γ2 B' :
    SemCWt γ1 Γ M (CF A) ->
    SemCWt (q .: γ2) (ctx_insert A Γ) M' B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (Nat.le_succ_diag_r n)) ->
    SemCWt γ Γ (cLet M M') B.
Proof with (eauto with semantics typing).
    unfold SemCWt. intros Hwt1 Hwt2 Hγ HB ρ mLower x Hnlower. subst.
    split; intros Hρ.
    - unfold down_compTy_until. rewrite non_func_up_down.  
      eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H. split; intros. 
      eapply let_fail. eapply Hwt1... 
      unfold non_func. congruence. 
      left. eapply let_fail. eapply Hwt1... 
      unfold non_func. congruence. 
      destruct H.
      eapply Hwt1 in H0. destruct H0... 
      destruct H0 as [T [Heval1 Hlrc1]]. simpl in Hlrc1.
      destruct Hlrc1 as [W [HT HLRV]]. subst. 
      eapply ρ_not_ok_cons in H... 
      eapply Hwt2 in H. destruct H.
      split; intros... eapply H0 in H1. 
      destruct H1...
      destruct H1 as [T [Heval' Hlrc']]. 
      right... eexists... split... 
      eapply lr_no_ok_rename_down_type_and_comp...
    - eapply ρ_maybe_ok_plus in Hρ. destruct Hρ.
      eapply Hwt1 in H. destruct H... 
      destruct H as [T [Heval1 Hlrc1]]. simpl in Hlrc1.
      destruct Hlrc1 as [W [HT HLRV]]. subst.
      eapply ρ_maybe_ok_cons in H0...
      eapply Hwt2 in H0. destruct H0...
      destruct H as [T [HEvalComp2 HLrc2]].
      right... eexists... split... 
      eapply lr_maybe_ok_rename_down_type_and_comp...
Qed.

Lemma ST_Inl V A1 A2 :
    SemVWt γ Γ V A1 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInl V) (VSum A1 A2).
Proof with (eauto with semantics typing).
    unfold SemVWt. intros IH ρ mLower x Hnlower. subst. 
    split; intros Hρ; eapply IH in Hρ...
    destruct Hρ... 
    destruct H as [W' [Heval Hlrv]].
    right. repeat eexists... 
Qed.

Lemma ST_Inr V A1 A2 :
    SemVWt γ Γ V A2 ->
    (* ----------------------- *)
    SemVWt γ Γ (vInr V) (VSum A1 A2).
Proof with (eauto with semantics typing).
  unfold SemVWt. intros IH ρ mLower x Hnlower. subst. 
  split; intros Hρ; eapply IH in Hρ...
  destruct Hρ... 
  destruct H as [W' [Heval Hlrv]].
  right. repeat eexists... 
Qed.

(* computations *)

Lemma ST_Ret V A :
    SemVWt γ Γ V A ->
    SemCWt γ Γ (cRet V) (CF A).
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros.
    split; intros. split; intros.
    eapply H in H0... 
    exfalso. apply H1. intros q A' B'.
    congruence.
    eapply H in H0... destruct H0...
    destruct H0 as [W [Heval Hlr]].
    right. eexists. split... simpl. 
    eexists. split...
Qed.

Lemma ST_Seq V M B γ1 γ2 :
    SemVWt γ1 Γ V VUnit ->
    SemCWt γ2 Γ M B ->
    γ = γ1 γ+ γ2 ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSeq V M) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros Hwt1 Hwt2 Hγ ρ mLower x Hnlower. subst. simpl in *.
    split; intros Hρ.
    - eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H. 
      eapply Hwt1 in H... destruct H.
      eapply Hwt1 in H0. eapply Hwt2 in H. destruct H0...
      destruct H0 as [W [Heval1 Hlrv]]... subst.
      destruct H. split; intros...
      eapply H0 in H1. destruct H1... 
      destruct H1 as [T [HEval2 Hlrc]]...
    - eapply ρ_maybe_ok_plus in Hρ. destruct Hρ.
      eapply Hwt1 in H. eapply Hwt2 in H0. destruct H...
      destruct H as [W [Heval1 Hlrv]]... subst.
      destruct H0... destruct H as [T [HEval2 Hlrc]]...
Qed.

Lemma ST_Case q1 q2 V A1 A2 M1 M2 B B1 B2 γ1 γ2:
    SemVWt γ1 Γ V (VSum A1 A2) ->
    SemCWt (q1 .: γ2) (ctx_insert A1 Γ) M1 B1 ->
    SemCWt (q2 .: γ2) (ctx_insert A2 Γ) M2 B2 ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B1 n (Nat.le_succ_diag_r n)) ->
    B = (down_compTy_until B2 n (Nat.le_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cCase V M1 M2) B.
Proof with (eauto with attributes semantics typing).
  unfold SemVWt, SemCWt. intros IHV IHM1 IHM2 Hγ HB1 HB2 ρ mLower x Hnlower. subst.
  split; intros Hρ.
  - eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H. 
    eapply IHV in H... destruct H. 
    unfold down_compTy_until in *.  
    eapply IHV in H0. clear IHV. destruct H0...
    destruct H0 as [W [HEval1 HLRV1]]... simpl in HLRV1. 
    destruct HLRV1 as [W' [[HW' HLRV'] | [HW' HLRV']]]; subst.
    + rewrite non_func_up_down.  eapply ρ_not_ok_cons in H... 
      eapply IHM1 in H. destruct H. split; intros... 
      eapply H0 in H1. destruct H1... 
      destruct H1 as [T [HevalT HLRC]]... right. eexists. split... 
      eapply lr_no_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
    + rewrite HB2. rewrite non_func_up_down. eapply ρ_not_ok_cons in H...
      eapply IHM2 in H. destruct H. split; intros... 
      eapply H0 in H1. destruct H1... 
      destruct H1 as [T [HevalT HLRC]]... right. eexists. split... 
      eapply lr_no_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
  - apply ρ_maybe_ok_plus in Hρ. destruct Hρ.
    eapply IHV in H. destruct H... clear IHV. unfold down_compTy_until in *.
    destruct H as [W [HEval1 HLRV1]]... simpl in HLRV1. 
    destruct HLRV1 as [W' [[HW' HLRV'] | [HW' HLRV']]]; subst.
    + eapply ρ_maybe_ok_cons in H0... 
      eapply IHM1 in H0. destruct H0...
      destruct H as [T [HevalT HLRC]]... right. eexists. split...
      eapply lr_maybe_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
    + rewrite HB2. eapply ρ_maybe_ok_cons in H0... 
      eapply IHM2 in H0. destruct H0...
      destruct H as [T [HevalT HLRC]]... right. eexists. split...
      eapply lr_maybe_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
Qed.

Lemma ST_Split q1 q2 V M A1 A2 B B' γ1 γ2 :
    SemVWt γ1 Γ V (VProd A1 A2) ->
    SemCWt (q1 .: (q2 .: γ2)) (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ)) M B' ->
    γ = γ1 γ+ γ2 ->
    B = (down_compTy_until B' n (le_succ_succ_diag_r n)) ->
(* ----------------------------------- *)
    SemCWt γ Γ (cSplit V M) B.
Proof with (eauto with semantics typing).
    unfold SemVWt, SemCWt. intros IHV IHM Hγ HB ρ mLower x Hnlower. subst. simpl in *. 
    split; intros Hρ.
    - eapply ρ_not_ok_or in Hρ. destruct Hρ. destruct H.  
      eapply IHV in H... destruct H.
      eapply IHV in H0. clear IHV. destruct H0...
      destruct H0 as [W [HEval1 HLRV1]]... 
      destruct HLRV1 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst. 
      eapply ρ_not_ok_cons in H... 
      eapply ρ_not_ok_cons with (W:=W1) in H...
      eapply IHM in H. destruct H.
      unfold down_compTy_until in *. rewrite non_func_up_down.
      split; intros... eapply H0 in H1. destruct H1... 
      destruct H1 as [T [HevalT HLRC]]...
      right. eexists. split...  
      eapply lr_no_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
      eapply lr_maybe_ok_up...
    - apply ρ_maybe_ok_plus in Hρ. destruct Hρ.
      eapply IHV in H. destruct H... clear IHV.
      destruct H as [W [HEval1 HLRV1]]... 
      destruct HLRV1 as [W1 [W2 [HW [HLRV1 HLRV2]]]]. subst.
      eapply ρ_maybe_ok_cons in H0... 
      eapply ρ_maybe_ok_cons with (W:=W1) in H0...
      eapply IHM in H0. destruct H0... clear IHM.
      destruct H as [T [HevalT HLRC]]... 
      right. eexists. split...  
      eapply lr_maybe_ok_rename_down_type_and_comp with (m:= n) (T:= T) in HLRC as HSB'...
      eapply lr_maybe_ok_up...
Qed.

End SemTyping.

#[export]Hint Resolve 
  ST_Var ST_Thunk ST_Unit ST_Pair ST_Inl ST_Inr ST_Abs
  ST_App ST_Force ST_Ret ST_Let ST_Split ST_Seq ST_Case 
  ST_CSub : strict_semtyping.