Require Export strictness.absence.cbpv.typing.
From Hammer Require Import Tactics.
Require Import Coq.Program.Equality.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.

Fixpoint map_ty {n m k} (ξ : attrs n -> attrs m) (T : Ty n k) : Ty m k :=
  match T with 
  | VUnit => VUnit
  | VThunk γ B => VThunk (ξ γ) (map_ty ξ B)
  | VProd A1 A2 => VProd (map_ty ξ A1) (map_ty ξ A2)
  | VSum A1 A2 => VSum (map_ty ξ A1) (map_ty ξ A2)
  | CF A => CF (map_ty ξ A)
  | CAbs q A B => CAbs q (map_ty ξ A) (map_ty ξ B)
  end
.

Definition scons_after_one {n} (q : attr) (γ : attrs (S n)) : attrs (S (S n)) :=
  fun fn : fin (S (S n)) => match fn with 
                            | None => γ var_zero 
                            | Some None => q 
                            | Some (Some fn) => γ (Some fn)
                            end.

Definition scons_after_two {n} (q : attr) (γ : attrs (S (S n))) : attrs (S (S (S n))) :=
fun fn : fin (S (S (S n))) => match fn with 
                          | None => γ var_zero 
                          | Some None => γ (Some None)
                          | Some (Some None) => q
                          | Some (Some (Some fn)) => γ (Some (Some fn))
                          end.                         

Definition up_ty_after_one {n k} q := @map_ty (S n) (S (S n)) k (scons_after_one q).
Definition up_ty_after_two {n k} q := @map_ty (S (S n)) (S (S (S n))) k (scons_after_two q).

Lemma up_map_after_one : forall n k (T : Ty n k) q1 q2, 
  up_ty_after_one q1 (up_Ty q2 T) = (up_Ty q2 (up_Ty q1 T)).
Proof with (eauto).
  intros. unfold up_Ty, up_ty_after_one. induction T; simpl in *; f_equal...
Qed.

Lemma up_map_after_two : forall n k (T : Ty n k) q1 q2 q3, 
  up_ty_after_two q1 (up_Ty q2 (up_Ty q3 T)) = (up_Ty q2 (up_Ty q3 (up_Ty q1 T))).
Proof with (eauto).
  intros. unfold up_Ty, up_ty_after_two; induction T; simpl in *; f_equal...
Qed.

Lemma up_down_after_two : forall n k (T : Ty (S (S n)) k) q, 
  up_Ty q (down_ty (down_ty T)) = down_ty (down_ty (up_ty_after_two q T)).
Proof with (eauto).
  intros. unfold up_Ty, up_ty_after_two, down_ty. induction T; simpl; f_equal...
Qed.

Lemma up_down_after_one : forall n k (T : Ty (S n) k) q, 
  up_Ty q (down_ty T) = down_ty (up_ty_after_one q T).
Proof with (eauto).
  intros. unfold up_Ty, up_ty_after_one, down_ty. induction T; simpl; f_equal...
Qed.

Fixpoint is_ren_Ty {n m k} (ξ : ren n m) (An : Ty n k) (Am : Ty m k) :=
  match An, Am with 
  | VUnit, VUnit => True
  | VThunk γn Bn, VThunk γm Bm => 
      ren_match ξ γn γm /\ is_ren_Ty ξ Bn Bm 
  | VProd A1n A2n, VProd A1m A2m => 
      is_ren_Ty ξ A1n A1m /\ is_ren_Ty ξ A2n A2m
  | VSum A1n A2n, VSum A1m A2m => 
      is_ren_Ty ξ A1n A1m /\ is_ren_Ty ξ A2n A2m
  | CF An, CF Am => 
      is_ren_Ty ξ An Am
  | CAbs q An Bn, CAbs q' Am Bm => q = q' /\ is_ren_Ty ξ An Am /\ is_ren_Ty ξ Bn Bm 
  | _, _ => False
  end
.

Definition is_ren_ValTy {n m} := @is_ren_Ty n m ValFlag.
Definition is_ren_CompTy {n m} := @is_ren_Ty n m CompFlag.  

Fixpoint default_or_preimage_Ty {n m k} id (ξ : ren n m) (Am : Ty m k) :=
  match Am with 
  | VUnit => True
  | VThunk γm Bm => default_or_preimage id γm ξ /\ default_or_preimage_Ty id ξ Bm
  | VProd A1m A2m => default_or_preimage_Ty id ξ A1m /\ default_or_preimage_Ty id ξ A2m
  | VSum A1m A2m => default_or_preimage_Ty id ξ A1m /\ default_or_preimage_Ty id ξ A2m
  | CF Am => default_or_preimage_Ty id ξ Am
  | CAbs q Am Bm => default_or_preimage_Ty id ξ Am /\ default_or_preimage_Ty id ξ Bm
  end
.

Definition default_or_preimage_valTy {n m} := @default_or_preimage_Ty n m ValFlag.
Definition default_or_preimage_compTy {n m} := @default_or_preimage_Ty n m CompFlag.

Lemma is_ren_ty_up : forall n k (T : Ty n k) q m (ξ : ren n m) T', 
    is_ren_Ty ξ T T' -> 
    is_ren_Ty (up_ren ξ) (up_Ty q T) (up_Ty q T').
Proof with eauto.
  induction T; simpl; intros; try destruct T'; simpl...
  - destruct H. split... apply ren_match_up...
  - destruct H. split...
  - destruct H. split...
  - destruct H, H0. subst. split... 
Qed.

Lemma ren_match_comp : forall n m p γ (γ' : attrs m) γ'' (ϕ : ren n m) (ξ : ren m p),
  ren_match ϕ γ γ' -> 
  ren_match ξ γ' γ'' -> 
  ren_match (ϕ >> ξ) γ γ''.
Proof.
  unfold ren_match. intros. 
  erewrite H. erewrite H0. f_equal.
Qed. 

Lemma is_ren_ty_shift : forall n k q (T : Ty n k), is_ren_Ty shift T (up_Ty q T).
Proof with eauto.
  intros. induction T; simpl...
  split... eapply ren_match_shift.
Qed.

Lemma ren_match_up_ren_after_one : forall n (γ : attrs (S n)) q, 
  ren_match up_ren' γ (scons_after_one q γ).
Proof.
  intros. intros i. unfold scons_after_one, up_ren'. destruct i; auto.
Qed.

Lemma ren_match_up2_ren_after_two : forall n (γ : attrs (S (S n))) q, 
  ren_match up2_ren' γ (scons_after_two q γ).
Proof.
  intros. intros i. unfold scons_after_two, up2_ren'. destruct i; auto. destruct f; auto.
Qed.

Lemma is_ren_ty_up_ren : forall n k q (T : Ty (S n) k),
  is_ren_Ty up_ren' T (map_ty (scons_after_one q) T).
Proof with eauto.
  intros. induction T; simpl...
  split... eapply ren_match_up_ren_after_one.
Qed.

Lemma is_ren_ty_up2_ren : forall n k q (T : Ty (S (S n)) k), 
  is_ren_Ty up2_ren' T (map_ty (scons_after_two q) T).
Proof with eauto.
  intros. induction T; simpl...
  split... eapply ren_match_up2_ren_after_two.
Qed.

Lemma is_default_ty_shift : forall n k q (T : Ty n k), default_or_preimage_Ty q shift (up_Ty q T).
Proof with eauto.
  intros. induction T; simpl...
  split... intros i. destruct i... right. exists f...
Qed.

Lemma is_default_ty_up_ren : forall n k q (T : Ty (S n) k), 
  default_or_preimage_Ty q up_ren' (up_ty_after_one q T).
Proof with eauto.
  intros. unfold up_ty_after_one. induction T; simpl...
  unfold scons_after_one, up_ren'. split... intros i. destruct i... destruct f... right. exists (Some f)...
  right. exists None. simpl. auto.
Qed.

Lemma is_default_ty_up2_ren : forall n k q (T : Ty (S (S n)) k), 
  default_or_preimage_Ty q up2_ren' (up_ty_after_two q T).
Proof with eauto.
  intros. unfold up_ty_after_two; induction T; simpl...
  unfold scons_after_one, up2_ren'. split... intros i. destruct i... 
  repeat destruct f... right. exists (Some (Some f))... right. exists (Some None)...
  right. exists None...
Qed.

Lemma is_default_ty_up : forall n k q q' (T : Ty n k) m (ξ : ren m n), 
    default_or_preimage_Ty q ξ T -> 
    default_or_preimage_Ty q (up_ren ξ) (up_Ty q' T).
Proof with eauto.
  induction T; simpl; intros...
  all: destruct H; split... apply ren_default_up...
Qed.

Lemma is_default_ty_down : forall n k q (T : Ty (S n) k) m (ξ : ren m n), 
    default_or_preimage_Ty q ξ (down_ty T) -> 
    default_or_preimage_Ty q (up_ren ξ) T.
Proof with eauto.
  induction T; simpl; intros...
  all: destruct H; split... intros i. destruct i. 
  + specialize (H f). destruct H... destruct H. subst.
    right. exists (Some x). auto.
  + right. exists None. auto. 
Qed.

Lemma is_ren_ty_deterministic : forall n k (T : Ty n k) q m (ξ : ren n m) T1 T2, 
    default_or_preimage_Ty q ξ T1 -> 
    default_or_preimage_Ty q ξ T2 -> 
    is_ren_Ty ξ T T1 -> 
    is_ren_Ty ξ T T2 -> 
    T1 = T2.
Proof with eauto.
  induction T; simpl; intros...
  - dependent destruction T1; dependent destruction T2; try contradiction...
  - dependent destruction T1; dependent destruction T2; try contradiction... 
    simpl in *. destruct H0, H1, H2, H. 
    eapply ren_match_determinstic in H1... subst. f_equal. eapply IHT...
  - dependent destruction T0; dependent destruction T3; try contradiction...
    simpl in *. destruct H1, H2, H, H0. f_equal...
  - dependent destruction T0; dependent destruction T3; try contradiction...
    simpl in *. destruct H1, H2, H, H0. f_equal...
  - dependent destruction T0; dependent destruction T3; try contradiction... 
    simpl in *. destruct H1, H2, H0, H, H3, H4.  subst. f_equal...
  - dependent destruction T1; dependent destruction T2; try contradiction... 
    simpl in *. f_equal...
Qed.

Lemma is_ren_ty_exists : forall n k (T : Ty n k) m q (ξ : ren n m), 
    ren_inj ξ -> 
    exists T', is_ren_Ty ξ T T' /\ default_or_preimage_Ty q ξ T'.
Proof with eauto.
  induction T; simpl; intros.
  - exists VUnit. split... simpl...
  - edestruct IHT as [T' [Hren Hdef]]...
    eapply match_pre_id_inj_sound with (default:=q) (fn:=γ) in H as Hsound. destruct Hsound. 
    exists (VThunk (match_pre_id ξ γ q) T').
    split... simpl...
  - edestruct IHT1... edestruct IHT2... destruct H0. destruct H1. 
    exists (VProd x x0). split... simpl...
  - edestruct IHT1... edestruct IHT2... destruct H0. destruct H1. 
    exists (VSum x x0). split... simpl...
  - edestruct IHT1... destruct H0. edestruct IHT2 with (ξ:= ξ)...
    destruct H2. exists (CAbs q x x0). split... simpl... 
  - edestruct IHT... destruct H0. exists (CF x). split... 
Qed.

Lemma is_ren_val_ty_exists : forall n,   
  (forall (A : ValTy n) m (ξ : ren n m), 
    ren_inj ξ -> exists A', is_ren_ValTy ξ A A' /\ default_or_preimage_valTy Unused ξ A').
Proof. intros. apply is_ren_ty_exists. auto. Qed. 

Lemma is_ren_comp_ty_exists : forall n,   
  (forall (B : CompTy n) m (ξ : ren n m),
    ren_inj ξ -> exists B', is_ren_CompTy ξ B B' /\ default_or_preimage_compTy Unused ξ B').
Proof. intros. apply is_ren_ty_exists. auto. Qed. 

Definition is_ren_ctx {n m} γctx (ξ : ren n m) (Γ : context n) (Γ' : context m) : Prop :=
  forall i, is_ren_ValTy ξ (Γ i) (Γ' (ξ i)) /\ default_or_preimage_valTy (γctx (ξ i)) ξ (Γ' (ξ i)).

Definition ren_wb {n m} q γctx (renamer : fin n -> fin m)
    (γ : attrs n) (γ' : attrs m) 
    (Γ : context n) (Γ' : context m): Prop :=
    ren_match renamer γ γ' 
    /\ is_ren_ctx γctx renamer Γ Γ'
    /\ default_or_preimage q γ' renamer
    /\ ren_inj renamer.

Lemma shift_wb : forall n (γ : attrs n) q (Γ : context n) (A : ValTy n),
    ren_wb q unused_vector shift γ (q .: γ) Γ (ctx_insert A Γ).
Proof with eauto.
    intros; split; try split; try split.
    - unfold is_ren_ctx, ctx_insert. simpl. apply is_ren_ty_shift.
    - unfold ctx_insert, default_or_preimage in *. simpl. 
      eapply is_default_ty_shift.  
    - unfold default_or_preimage. intros j.
      destruct j; simpl. right. exists f...
      left...
    - intros i j H1. sinvert H1...
Qed.

Lemma up_ren_wb : forall n (γ : attrs n) q Γ (A1 A0 : ValTy n),
      ren_wb Unused unused_vector up_ren' 
      (q .: γ) (q .: (Unused .: γ)) 
      (ctx_insert A1 Γ) (ctx_insert (up_Ty Unused A1) (ctx_insert A0 Γ)).
Proof with eauto.
    intros. split; try split; try split;
        try solve [unfold ren_match; intros; destruct i; auto].
    - unfold ctx_insert, up_valTy. destruct i; simpl.
      repeat rewrite <-up_map_after_one; apply is_ren_ty_up_ren.
      rewrite <-up_map_after_one. apply is_ren_ty_up_ren.
    - unfold ctx_insert, up_valTy. destruct i; simpl;
      repeat rewrite <-up_map_after_one; apply is_default_ty_up_ren.
    - unfold default_or_preimage. destruct j as [[j'' | ] | ]; auto; right;
        [ exists (Some j'') | exists var_zero ]; auto.
    - unfold ren_inj. intros i1 i2 H1.
        destruct i1 as [i1' | ], i2 as [i2' | ]; inversion H1; auto.
Qed.

Lemma up2_ren_wb : forall n (γ : attrs n) q1 q2 Γ (A1 A2 A0 : ValTy n),
    ren_wb Unused unused_vector up2_ren' (q1 .: (q2 .: γ)) (q1 .: (q2 .: (Unused .: γ)))
        (ctx_insert (up_Ty Unused A1) (ctx_insert  A2 Γ)) 
        (ctx_insert (up_Ty Unused (up_Ty Unused A1)) (ctx_insert (up_Ty Unused A2) (ctx_insert A0 Γ))).
Proof.
    intros. split... all: try split... all: try split...
    all: try solve [unfold ren_match; intros; destruct i as [[i'' |] | ]; auto].
    - unfold ctx_insert, up_valTy; destruct i; try destruct f; 
      simpl; repeat erewrite H; repeat rewrite <-up_map_after_two; apply is_ren_ty_up2_ren...
    - unfold ctx_insert, up_valTy; destruct i; try destruct f; simpl; repeat erewrite H;
      repeat rewrite <-up_map_after_two; apply is_default_ty_up2_ren...
    - unfold default_or_preimage; destruct j as [[[j''' | ] | ] | ]; auto; right;
        [ exists (Some (Some j''')) | exists (Some None) | exists var_zero ];
        auto.
    - unfold ren_inj; intros i1 i2 H1;
        destruct i1 as [[ i1'' | ] | ], i2 as [[ i2'' | ] | ];
        inversion H1; auto.
Qed.

Lemma ren_wb_unused_vector : forall n m (renamer : fin n -> fin m) (γ : attrs m) 
    (Γ : context n) (Γ' : context m),
    ren_wb Unused unused_vector renamer unused_vector γ Γ Γ' ->
    γ = unused_vector.
Proof with eauto.
    intros. destruct H as [H1 [H2 [H3 H4]]]. 
    apply functional_extensionality. intros x. destruct (H3 x)... 
    destruct H. subst. specialize (H1 x0). rewrite <-H1. 
    unfold unused_vector...
Qed.

Lemma split_ren_add {n m} q (renamer : fin n -> fin m)
    (γ γ1 γ2 : attrs n) (γ' : attrs m) γctx 
    (Γ : context n) (Γ' : context m) :
    γ = γ1 γ+ γ2 ->
    ren_wb q γctx renamer γ γ' Γ Γ' ->
    exists γ1' γ2', (γ' = γ1' γ+ γ2')
        /\ ren_wb q γctx renamer γ1 γ1' Γ Γ' /\ ren_wb q γctx renamer γ2 γ2' Γ Γ'.
Proof.
    intros Hq [H1 [H2 [H3 H4]]].
    unfold default_or_preimage in H3.
    exists (match_pre_id renamer γ1 q).
    exists (match_pre_id renamer γ2 q).
    split; try split; try split; try split; try split;
        try apply match_pre_id_inj_sound; auto.
    - apply functional_extensionality.
      intros j. unfold attr_vector_add. unfold match_pre_id.
      destruct (ren_preimage_dec renamer j). subst. 
      + unfold ren_match in H1. specialize H1 with i. 
        rewrite <- H1. auto with attributes.
      + specialize H3 with j as [H3 | [i H3]].
        * rewrite H3. autorewrite with attributes. eauto with attributes.
        * specialize H with i. subst. contradiction.
    - edestruct H2. eapply H.
    - edestruct H2. eapply H0.
    - edestruct H2. eapply H.
    - edestruct H2. eapply H0.
Qed.

Definition match_ren_le {n m} q (renamer : fin n -> fin m) (γ1 γ2 : attrs n) (γ1' : attrs m) 
  (Γ : context n) (Γ' : context m) γctx :
  γ1 γ<= γ2 ->
  ren_wb q γctx renamer γ1 γ1' Γ Γ' ->
  exists γ2' , γ1' γ<= γ2' /\ ren_wb q γctx renamer γ2 γ2' Γ Γ'.
Proof with (eauto with attributes).
  intros Hg [H1 [H2 [H3 H4]]]. 
  unfold default_or_preimage in H3. exists (match_pre_id renamer γ2 q).
  repeat split...
  - intros j. unfold match_pre_id. destruct (ren_preimage_dec renamer j).
    + subst. unfold ren_match in H1. rewrite <- H1. apply Hg.
    + specialize H3 with j as [H3 | [i H3]].
        * rewrite H3. apply attr_le_refl.
        * specialize H with i. subst. contradiction.
  - apply match_pre_id_inj_sound... 
  - edestruct H2...
  - edestruct H2...
  - intros j. unfold match_pre_id. destruct (ren_preimage_dec renamer j)...
Qed.

(* Definition match_ren_lazify {n m} q (renamer : fin n -> fin m) (γ1 : attrs n) (γ2' : attrs m) 
  (Γ : context n) (Γ' : context m) γctx :
  ren_wb q γctx renamer (lazify_attrs γ1) γ2' Γ Γ' ->
  exists γ1' , γ2' = lazify_attrs γ1' /\ ren_wb q γctx renamer γ1 γ1' Γ Γ'.
Proof with (eauto with attributes).
  intros [H1 [H2 [H3 H4]]]. 
  unfold default_or_preimage in H3. exists (match_pre_id renamer γ1 q).
  repeat split...
  - apply functional_extensionality. intros j. unfold match_pre_id, lazify_attrs in *. 
    destruct (ren_preimage_dec renamer j).
    + subst. unfold ren_match in H1. rewrite <- H1. auto. 
    + specialize H3 with j as [H3 | [i H3]].
        * rewrite H3. apply attr_le_refl.
        * specialize H with i. subst. contradiction.
  - apply match_pre_id_inj_sound... 
  - edestruct H2...
  - edestruct H2...
  - intros j. unfold match_pre_id. destruct (ren_preimage_dec renamer j)...
Qed.*)

Lemma ren_wb_up {n m} (renamer : fin n -> fin m)
    (γ : attrs n) (γ' : attrs m) γctx q
    (Γ : context n) (Γ' : context m) (A : ValTy n) (A' : ValTy m) :
        is_ren_ValTy renamer A A' ->
        default_or_preimage_valTy Unused renamer A' ->
        ren_wb Unused γctx renamer γ γ' Γ Γ' ->
        ren_wb Unused (Unused .: γctx) (up_ren renamer) (q .: γ) (q .: γ') (ctx_insert A Γ) (ctx_insert A' Γ').
Proof with (eauto).
    intros. destruct H1 as [Hγ [HΓ [Hpre Hinj]]]. split; try split; try split.
    - unfold ren_match. intros. destruct i; simpl...
    - unfold ctx_insert. destruct i; simpl; try erewrite H2;
      apply is_ren_ty_up. edestruct HΓ... unfold is_ren_ValTy in H...
    - unfold ctx_insert. destruct i; simpl; try apply is_default_ty_up...
      edestruct HΓ... 
    - apply ren_default_up...
    - apply ren_inj_up_ren...
Qed. 

Lemma ren_match_down_up :
  forall n m (ξ : ren n m) (fn : fin (S n) -> attr) (fm : fin m -> attr),
  ren_match ξ (ren_env fn shift) fm ->
  exists fsm, fm = (ren_env fsm shift) /\ ren_match (up_ren ξ) fn fsm .
Proof with (eauto).
  unfold ren_match, up_ren, ren_env. intros.
  exists (fun sm => match sm with Some i => fm i | None => fn var_zero end). repeat split.
  - intros. destruct i; simpl; auto. eapply H.
Qed. 

Lemma is_ren_ty_down : forall n m k (renamer : ren n m) (T : Ty (S n) k) T',
  is_ren_Ty renamer (down_ty T) T' ->
  ren_inj renamer -> 
  exists T'', T' = down_ty T'' /\ is_ren_Ty (up_ren renamer) T T''.
Proof with (eauto).
    intros. induction T; simpl in *. 
    - destruct T'; try contradiction. exists VUnit. split...
    - destruct T'; try contradiction. destruct H.
      apply ren_match_down_up in H. destruct H as [γ' [Hγ' Hmatch]].
      subst. edestruct IHT... destruct H. subst.
      unfold down_ty in *. exists (VThunk γ' x). simpl. split...
    - destruct T'; try contradiction. destruct H. 
      edestruct IHT1, IHT2... destruct H2, H3.
      subst. exists (VProd x x0). split...
    - destruct T'; try contradiction. destruct H. 
      edestruct IHT1, IHT2... destruct H2, H3.
      subst. exists (VSum x x0). split...
    - destruct T'; try contradiction. destruct H, H1. subst.
      edestruct IHT1, IHT2... destruct H, H3. subst... 
      exists (CAbs q0 x x0). split...
    - destruct T'; try contradiction. edestruct IHT...
      destruct H1. subst. exists (CF x). split...
Qed.

Lemma ren_match_lazify : forall n m (renamer : ren n m) γ1 γ2 γ3,
  ren_match renamer (lazify_attrs γ1) γ2 -> 
  ren_match renamer γ1 γ3 ->
  default_or_preimage Unused γ2 renamer ->
  default_or_preimage Unused γ3 renamer ->
  ren_inj renamer ->
  γ2 = lazify_attrs γ3.
Proof.
  intros. unfold ren_match, lazify_attrs, default_or_preimage in *. 
  apply functional_extensionality. intros.
  specialize (H1 x). specialize (H2 x). destruct H1, H2; simpl in *.
  - rewrite H1. rewrite H2. auto.
  - rewrite H1. destruct H2. subst. specialize (H x0). specialize (H0 x0). 
    rewrite <-H0. rewrite H. auto.
  - rewrite H2. destruct H1. subst. specialize (H x0). specialize (H0 x0). 
    rewrite <-H. rewrite H0. rewrite H2. auto.
  - destruct H1, H2. subst. apply H3 in H2. subst. 
    specialize (H x1). specialize (H0 x1). rewrite <-H0. symmetry. auto.       
Qed.

Lemma type_pres_renaming : forall n γ Γ,
(forall V A, (VWt γ Γ V A)
    -> forall m (renamer: fin n -> fin m) γ' Γ' A',
        ren_wb Unused unused_vector renamer γ γ' Γ Γ' ->
        default_or_preimage_valTy Unused renamer A' ->
        is_ren_ValTy renamer A A' 
    -> VWt γ' Γ' (ren_Val renamer V) A')
/\  (forall M B, (CWt γ Γ M B)
    -> forall m (renamer: fin n -> fin m) γ' Γ' B',
        ren_wb Unused unused_vector renamer γ γ' Γ Γ' -> 
        default_or_preimage_compTy Unused renamer B' ->
        is_ren_CompTy renamer B B'
    -> CWt γ' Γ' (ren_Comp renamer M) B').
Proof with (eauto with typing).
    apply Wt_mutual; intros; subst; simpl in *.
    (* var *)
    - destruct H as [Hγ [HΓ [Hpre Hinj]]]. 
      specialize (HΓ i). destruct HΓ.  
      econstructor. eapply is_ren_ty_deterministic...   
      eapply functional_extensionality. intros x. 
      destruct (fin_eqb x (renamer i)) eqn:h.
      + rewrite fin_eqb_eq in h. subst. 
        rewrite env_set_same_index. specialize (Hγ i). rewrite env_set_same_index in Hγ... 
      + rewrite fin_eqb_neq in h. rewrite <-env_set_diff_index... 
        specialize (Hpre x). destruct Hpre; unfold unused_vector...
        destruct H3. subst. specialize (Hγ x0). rewrite <-Hγ.
        rewrite <-env_set_diff_index... intros contra. subst. congruence.  
    (* unit *)
    - dependent destruction A'; try contradiction.
      destruct H as [Hγ [HΓ [Hpre Hinj]]]. econstructor. apply functional_extensionality. intros.
      specialize (Hpre x). destruct Hpre; unfold unused_vector...
      destruct H. subst. specialize (Hγ x0). rewrite <-Hγ. unfold unused_vector...
    (* thunk *)
    - dependent destruction A'; try contradiction. destruct H2. simpl in H1. destruct H1.
      destruct H0 as [Hγ [HΓ [Hpre Hinj]]]. econstructor. eapply H... 
      + repeat split... edestruct HΓ... edestruct HΓ...
      + eapply ren_match_lazify...
    (* pair *)
    - dependent destruction A'; try contradiction. simpl in H2. destruct H2, H3.
      eapply split_ren_add in H1 as [γ1' [γ2' [Hmult [Hwb1 Hwb2]]]]... 
    (* inl *)
    - dependent destruction A'; try contradiction. simpl in H1. destruct H2, H1...
    (* inr *)
    - dependent destruction A'; try contradiction. simpl in H1. destruct H2, H1...
    (* ret *)
    - dependent destruction B'; try contradiction. simpl in H1... 
    (* let *)
    - unfold down_compTy_until, upRen_Val_Val in *. erewrite down_ty_one in H3.
      eapply split_ren_add in H1 as [γ1' [γ2' [Hadd [Hwb1 Hwb2]]]]... subst.
      pose proof Hwb1 as Hwbcopy. destruct Hwbcopy as [Hγ1 [HΓ1 [Hpre1 Hinj1]]].
      eapply is_ren_val_ty_exists with (A:=A) in Hinj1 as Hexists. 
      destruct Hexists as [A' [HrenA HdefA]]. 
      eapply H with (B':=CF A') in Hwb1... 
      eapply ren_inj_up_ren in Hinj1 as Hupinj.
      eapply ren_wb_up with (q:= q) in Hwb2...
      rewrite unused_vector_cons in Hwb2.
      unfold is_ren_CompTy in *.
      assert (exists B'',
        B'0 = down_ty B'' /\ 
        is_ren_Ty (up_ren renamer) B' B'').
      eapply is_ren_ty_down...  
      destruct H1. destruct H1. 
      specialize (H0 (S m) (up_ren renamer) (q .: γ2') (ctx_insert A' Γ') x). subst.
      eapply H0 in Hwb2...
      econstructor... 
      unfold down_compTy_until; erewrite down_ty_one...
      eapply is_default_ty_down...
    (* force *)
    - eapply split_ren_add in H0 as [γ1' [γ2' [Hadd [Hwb1 Hwb2]]]]... subst.
      eapply H in Hwb1... simpl. split... destruct Hwb2. destruct H3. destruct H4...
      simpl. split... destruct Hwb2...
    (* seq *)
    - eapply split_ren_add in H1 as [γ1' [γ2' [Hadd [Hwb1 Hwb2]]]]... subst.
      eapply H in Hwb1... 
      unfold default_or_preimage_valTy. simpl...
      unfold is_ren_ValTy. simpl...
    (* split *)  
    - eapply split_ren_add in H1 as [γ1'' [γ2'' [Hadd [Hwb1 Hwb2]]]]... subst.
      pose proof Hwb1 as Hwbcopy. destruct Hwbcopy as [Hγ1 [HΓ1 [Hpre1 Hinj1]]].
      eapply is_ren_val_ty_exists with (A:=(VProd A1 A2)) in Hinj1 as Hexists.
      destruct Hexists as [A' [HisRenA HdefaultA]]. pose proof HdefaultA.
      eapply H in HdefaultA... simpl in HisRenA. dependent destruction A'; try contradiction.
      destruct HisRenA. destruct H1. 
      eapply ren_inj_up_ren in Hinj1 as Hupinj2. eapply ren_inj_up_ren in Hupinj2 as Hupinj1.
      eapply ren_wb_up with (q:=q2) in Hwb2...
      eapply ren_wb_up with (A:=Unused A↑ A1) (q:=q1) in Hwb2...
      2: eapply is_ren_ty_up... 2: eapply is_default_ty_up...
      unfold down_compTy_until in *.  erewrite <-down_ty_twice in H3.
      repeat erewrite down_ty_one in H3. eapply is_ren_ty_down in H3...
      destruct H3 as [Tinter [Binter interRen]]. subst.
      eapply is_ren_ty_down in interRen...
      destruct interRen as [T'' [def'' ren'']]. subst.
      repeat rewrite unused_vector_cons in Hwb2.
      eapply H0 in Hwb2... 
      econstructor... erewrite <-down_compTy_twice. 
      unfold down_compTy_until. repeat erewrite down_ty_one...
      Unshelve. all: auto.
      eapply is_default_ty_down. eapply is_default_ty_down...
    (* case *) 
    - eapply split_ren_add in H2 as [γ1'' [γ'' [Hadd [Hwb1 Hwb2]]]]... subst.
      pose proof Hwb1 as Hwbcopy. destruct Hwbcopy as [Hγ1 [HΓ1 [Hpre1 Hinj1]]].
      eapply is_ren_val_ty_exists with (A:=(VSum A1 A2)) in Hinj1 as Hexists.
      destruct Hexists as [A' [HisRenA HdefaultA]]. pose proof HdefaultA.
      eapply H in HdefaultA... simpl in HisRenA. dependent destruction A'; try contradiction.
      destruct HisRenA. destruct H2. 
      eapply ren_inj_up_ren in Hinj1 as Hupinj.
      eapply ren_wb_up with (A:=A1) in Hwb2 as HwbL... 
      eapply ren_wb_up with (A:=A2) in Hwb2 as HwbR... 
      unfold down_compTy_until in *. pose proof H4.
      rewrite e1 in H8.
      erewrite down_ty_one in H4.
      eapply is_ren_ty_down in H4... 
      destruct H4 as [B'' [Hdef Hren]].
      erewrite down_ty_one in H8.
      eapply is_ren_ty_down in H8... 
      destruct H8 as [B1'' [Hdef1 Hren1]]. subst.
      rewrite unused_vector_cons in HwbL. rewrite unused_vector_cons in HwbR.
      eapply H0 in HwbL. 3: eapply Hren. 2: eapply is_default_ty_down...
      eapply H1 in HwbR... 2: rewrite Hdef1 in H3; eapply is_default_ty_down...
      econstructor... all: unfold down_compTy_until; erewrite <-down_ty_one... 
      repeat erewrite down_ty_one... 
    (* abs *)
    - unfold is_ren_CompTy in H2. simpl in H2. dependent destruction B'0; try contradiction. 
      unfold default_or_preimage_compTy in H1. simpl in H1. 
      destruct H1, H2, H4. subst. 
      unfold down_compTy_until in H5.
      rewrite down_ty_one in H5.
      eapply is_ren_ty_down in H5...
      destruct H5 as [B'' [HBeq Hren]]. subst. 2: destruct H0; firstorder.
      econstructor...
      eapply H... rewrite <-unused_vector_cons. eapply ren_wb_up...
      eapply is_default_ty_down...
      unfold down_compTy_until. erewrite down_ty_one...
      Unshelve. lia. 
    (* app *)
    - eapply split_ren_add in H1 as [γ1' [γ2' [Hadd [Hwb1 Hwb2]]]]... subst. 
      pose proof Hwb1 as Hwbcopy. destruct Hwbcopy as [Hγ1 [HΓ1 [Hpre1 Hinj1]]].
      pose proof Hwb2 as Hwbcopy. destruct Hwbcopy as [Hγ2 [HΓ2 [Hpre2 Hinj2]]].
      eapply is_ren_comp_ty_exists with (B:=CAbs q A B) in Hinj1 as Hexists.
      destruct Hexists as [F' [HisRenF HdefaultF]]. 
      dependent destruction F'; try contradiction. destruct HisRenF. 
      pose proof HdefaultF. subst. destruct H4, H5. 
      eapply H0 in Hwb2... eapply H in HdefaultF... 
      2: split...
      econstructor... eapply H... split... split...  
    (* comp sub *)
    - eapply match_ren_le in H0 as [γ'' [Hle Hwb]]... 
Qed.