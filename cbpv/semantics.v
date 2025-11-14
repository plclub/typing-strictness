Require Export strictness.cbpv.syntax strictness.cbpv.typing.
From Coq Require Export PeanoNat.
From Coq Require Export Bool.
Require Import Coq.Program.Equality.
From Coq Require Import FunctionalExtensionality.
Require Import Psatz.
From Hammer Require Import Tactics.

(* CBPV values and computations, as in Figure 8 *)
Inductive Clos : Kind ->  Type :=
| Absent : Clos ValFlag
| Unit : Clos ValFlag
| Thunk (mOuter : nat) mInner (γ' : attrs mOuter)  (ρ : fin mInner -> Clos ValFlag) (M : Comp mInner) : Clos ValFlag
| Pair (W1 W2 : Clos ValFlag) : Clos ValFlag
| Inl (W : Clos ValFlag) : Clos ValFlag
| Inr (W : Clos ValFlag) : Clos ValFlag
| Return (W : Clos ValFlag) : Clos CompFlag 
| Closure (mOuter : nat) mInner (γ' : attrs mOuter) (ρ : fin mInner -> Clos ValFlag) (M : Comp (S mInner)) : Clos CompFlag.

Definition ClosValue := Clos ValFlag.
Definition ClosComp := Clos CompFlag.

(* CBPV environments, as in Figure 8 *)
Definition env n := fin n -> ClosValue.

Fact min_le : forall m n, min m n <= m. lia. Qed. 

Fixpoint down_clos {k} scope (C : Clos k) : Clos k := 
  match C with 
  | Absent => Absent
  | Unit => Unit 
  | Thunk n m γ' ρ M => Thunk (min n scope) m (down_env_until γ' (min n scope) (min_le n scope)) ρ M
  | Pair W1 W2 => Pair (down_clos scope W1) (down_clos scope W2)
  | Inl W => Inl (down_clos scope W)
  | Inr W => Inr (down_clos scope W)
  | Return W => Return (down_clos scope W)
  | Closure n m γ' ρ M => Closure (min n scope) m (down_env_until γ' (min n scope) (min_le n scope)) ρ M
  end.


(* Value and computation rescoping *)
Definition down_value := @down_clos ValFlag.
Definition down_comp := @down_clos CompFlag.

Notation "scope 'W↓' W" := (down_value scope W) (at level 85).
Notation "scope 'T↓' T" := (down_comp scope T) (at level 85).

Fact down_clos_twice {k} scope1 scope2 (C : Clos k) :
  (down_clos scope1 (down_clos scope2 C)) = (down_clos (min scope1 scope2) C).
Proof.
  induction C; simpl; f_equal; auto.
  - assert (min (min mOuter scope2) scope1 = min mOuter (min scope1 scope2)) by lia.
    remember (min_le mOuter scope2) as p. clear Heqp.
    remember (min_le (Init.Nat.min mOuter scope2) scope1) as p2. clear Heqp2.
    revert p. revert p2.
    rewrite H0. intros. erewrite down_env_twice; eauto.
  - assert (min (min mOuter scope2) scope1 = min mOuter (min scope1 scope2)) by lia.
    remember (min_le mOuter scope2) as p. clear Heqp.
    remember (min_le (Init.Nat.min mOuter scope2) scope1) as p2. clear Heqp2.
    revert p. revert p2.
    rewrite H0. intros. erewrite down_env_twice; eauto.
Qed.

Fact down_value_twice scope1 scope2 (W: ClosValue) :
  (scope1 W↓ (scope2 W↓ W)) = ((min scope1 scope2) W↓ W).
Proof. apply down_clos_twice. Qed.

Fact down_comp_twice scope1 scope2 (T : ClosComp) :
  (scope1 T↓ (scope2 T↓ T)) = ((min scope1 scope2) T↓ T).
Proof. apply down_clos_twice. Qed.

Fixpoint well_scoped_clos {k} (C : Clos k) max_scope :=
  match C with 
  | Absent => True
  | Unit => True 
  | Thunk n m γ ρ M => n <= max_scope 
  | Pair W1 W2 => well_scoped_clos W1 max_scope /\ well_scoped_clos W2 max_scope
  | Inl W => well_scoped_clos W max_scope
  | Inr W => well_scoped_clos W max_scope
  | Return W => well_scoped_clos W max_scope
  | Closure n _ _ ρ _  => n <= max_scope
end.

Definition well_scoped_value := @well_scoped_clos ValFlag.
Definition well_scoped_env {n} (ρ : env n) m := forall i, well_scoped_value (ρ i) m.
Definition well_scoped_comp := @well_scoped_clos CompFlag.

Fact well_scoped_clos_down_redundant n k m (C : Clos k) :
  well_scoped_clos C n ->
  n <= m ->
  C = (down_clos m C).
Proof.
  induction C; intros; simpl in *; f_equal; auto.
  - remember (min_le mOuter m) as p. clear Heqp. revert p. 
    assert (min mOuter m = mOuter) by lia. rewrite H2.
    intros. f_equal. apply down_env_same. 
  - destruct H. apply IHC1; auto.
  - destruct H. apply IHC2; auto.
  - remember (min_le mOuter m) as p. clear Heqp. revert p. 
    assert (min mOuter m = mOuter) by lia. rewrite H2.
    intros. f_equal. apply down_env_same. 
Qed.

(* CBPV semantics, as in Figure 9 *)
Inductive EvalVal {n} (γ : attrs n) (ρ : env n) : Val n -> ClosValue -> Prop :=
  | E_Var i W :
    W = ρ i ->
    γ = (lazyvector <- Strict @ i) ->
    W <> Absent ->
    (* ============================================== *)
    EvalVal γ ρ (vVar i) W

  | E_Unit :
    γ = lazyvector ->
    (* =========================== *)
    EvalVal γ ρ vUnit Unit 

  | E_Thunk M γ' :
    γ = lazyvector ->
    (* ========================================== *)
    EvalVal γ ρ (vThunk M) (Thunk n n γ' ρ M)

  | E_VPair γ1 γ2 V1 V2 W1 W2 :
    EvalVal γ1 ρ V1 W1 ->
    EvalVal γ2 ρ V2 W2 ->
    γ = γ1 γ+ γ2 ->
    (* ========================================= *)
    EvalVal γ ρ (vPair V1 V2) (Pair W1 W2)

  | E_Inl V W :
    EvalVal γ ρ V W ->
    (* =============================== *)
    EvalVal γ ρ (vInl V) (Inl W)

  | E_Inr V W :
    EvalVal γ ρ V W ->
    (* ================================ *)
    EvalVal γ ρ (vInr V) (Inr W)
.

Inductive EvalComp {n} (γ : attrs n) (ρ : env n) : Comp n -> ClosComp -> Prop :=
| E_Abs M :
  (* ========================================== *)
  EvalComp γ ρ (cAbs M) (Closure n n γ ρ M)

| E_AppAbs n' m q γ1 γ2 γ' γUp H M M' V T T' W ρ':
  EvalComp γ1 ρ M (Closure n' m γ' ρ' M') ->
  EvalVal γ2 ρ V W ->
  γ' = down_env_until γUp n' H ->
  EvalComp (q .: γUp) ((n' W↓ W) .: ρ') M' T' ->
  γ = γ1 γ+ γ2 ->
  T = (n' T↓ T') ->
  (* ======================================== *)
  EvalComp γ ρ (cApp M V) T 

| E_Split q1 q2 γ1 γ2 V N W1 W2 T T' :
  EvalVal γ1 ρ V (Pair W1 W2) ->
  EvalComp (q1 .: (q2 .: γ2)) (W1 .: (W2 .: ρ)) N T' ->
  γ = γ1 γ+ γ2 ->
  T = (n T↓ T') ->
  (* ================================================ *)
  EvalComp γ ρ (cSplit V N) T

| E_Ret V W :
  EvalVal γ ρ V W ->
  (* ==================================== *)
  EvalComp γ ρ (cRet V) (Return W)

| E_LetRet γ1 γ2 q M N W T T' :
  EvalComp γ1 ρ M (Return W) ->
  EvalComp (q .: γ2) (W .: ρ) N T' ->
  γ = γ1 γ+ γ2 ->
  T = (n T↓ T') ->
  (* ========================================== *)
  EvalComp γ ρ (cLet M N) T

| E_Force mInner mOuter (γ2'' : attrs n) γ1 (γ2 : attrs mOuter) γ2' V M T T' ρ' Hn HInner :
  EvalVal γ1 ρ V (Thunk mOuter mInner γ2 ρ' M) ->
  EvalComp γ2' ρ' M T' ->
  down_env_until γ2' mOuter HInner = γ2 ->
  down_env_until γ2'' mOuter Hn = γ2 ->
  γ = γ1 γ+ γ2'' ->
  T = (mOuter T↓ T') ->
  (* ===================================== *)
  EvalComp γ ρ (cForce V) T

| E_Seq γ1 γ2 V N T :
  EvalVal γ1 ρ V Unit ->
  EvalComp γ2 ρ N T ->
  γ = γ1 γ+ γ2 ->
  (* ======================= *)
  EvalComp γ ρ (cSeq V N) T

| E_Casel γ1 γ2 q V M1 M2 W T T' :
  EvalVal γ1 ρ V (Inl W) ->
  EvalComp (q .: γ2) (W .: ρ) M1 T' ->
  γ = γ1 γ+ γ2 ->
  T = (n T↓ T') ->
  (* ================================= *)
  EvalComp γ ρ (cCase V M1 M2) T

| E_Caser γ1 γ2 q V M1 M2 W T T' :
  EvalVal γ1 ρ V (Inr W) ->
  EvalComp (q .: γ2) (W .: ρ) M2 T' ->
  γ = γ1 γ+ γ2 ->
  T = (n T↓ T') ->
  (* ================================= *)
  EvalComp γ ρ (cCase V M1 M2) T

| E_CSub M γ' B:
  EvalComp γ' ρ M B -> 
  γ γ<= γ' -> 
(* ----------------------------------- *)
  EvalComp γ ρ (cSub M) B
.

Hint Constructors EvalVal EvalComp : semantics.

(* Equality up to attributes, as in Figure 14 *)
Inductive eq_up_to_attrs : forall (k : Kind), Clos k -> Clos k -> Prop :=
  | Eq_Absent : eq_up_to_attrs ValFlag Absent Absent
  | Eq_Unit : eq_up_to_attrs ValFlag Unit Unit
  | Eq_Thunk n m γ γ' ρ ρ' M :
    (forall i, eq_up_to_attrs ValFlag (ρ i) (ρ' i)) ->
    eq_up_to_attrs ValFlag (Thunk n m γ ρ M) (Thunk n m γ' ρ' M) 

  | Eq_Pair W1 W2 W1' W2' :
    eq_up_to_attrs ValFlag W1 W1' ->
    eq_up_to_attrs ValFlag W2 W2' ->
    eq_up_to_attrs ValFlag (Pair W1 W2) (Pair W1' W2')

  | Eq_Inl W W' : 
    eq_up_to_attrs ValFlag W W' ->
    eq_up_to_attrs ValFlag (Inl W) (Inl W')

  | Eq_Inr W W' : 
    eq_up_to_attrs ValFlag W W' ->
    eq_up_to_attrs ValFlag (Inr W) (Inr W')

  | Eq_Return W W' : 
    eq_up_to_attrs ValFlag W W' ->
    eq_up_to_attrs CompFlag (Return W) (Return W')

  | Eq_Closure n m γ γ' ρ ρ' M :
    (forall i, eq_up_to_attrs ValFlag (ρ i) (ρ' i)) ->
    eq_up_to_attrs CompFlag (Closure n m γ ρ M) (Closure n m γ' ρ' M) 
.

Arguments eq_up_to_attrs {k}.

Hint Constructors eq_up_to_attrs : semantics.

Lemma eq_up_to_attrs_down : forall n k (C1 C2 : Clos k),
  eq_up_to_attrs C1 C2 -> 
  eq_up_to_attrs (down_clos n C1) (down_clos n C2).
Proof with (eauto with semantics).
  intros. induction H; simpl in *...
Qed.

Lemma eq_up_to_attrs_refl : forall k (C : Clos k), eq_up_to_attrs C C.
Proof with (eauto with semantics).
  intros. induction C...
Qed.

Lemma eq_up_to_attrs_sym : forall k (C1 C2 : Clos k), 
  eq_up_to_attrs C1 C2 ->
  eq_up_to_attrs C2 C1.
Proof with (eauto with semantics).
  intros. induction H...
Qed.

(* Environment equality up to attributes, as in Figure 14 *)
Definition eq_env_up_to_attrs {n} (ρ1 ρ2 : env n) :=
  forall i, eq_up_to_attrs (ρ1 i) (ρ2 i).

Lemma eq_env_up_to_attrs_refl : forall n (ρ : env n),
  eq_env_up_to_attrs ρ ρ.
Proof.
  intros n ρ i. apply eq_up_to_attrs_refl.
Qed.

Lemma eq_env_up_to_attrs_sym : forall n (ρ1 ρ2 : env n),
  eq_env_up_to_attrs ρ1 ρ2 ->
  eq_env_up_to_attrs ρ2 ρ1.
Proof.
  intros. intros i. eapply eq_up_to_attrs_sym; eauto.
Qed.

Lemma eq_env_up_to_attrs_scons : forall n (ρ1 ρ2 : env n) W1 W2,
  eq_up_to_attrs W1 W2 ->
  eq_env_up_to_attrs ρ1 ρ2 ->
  eq_env_up_to_attrs (W1 .: ρ1) (W2 .: ρ2).
Proof.
  intros. intros i. destruct i; simpl; eauto.
Qed.

Hint Resolve 
  eq_up_to_attrs_down eq_up_to_attrs_refl 
  eq_env_up_to_attrs_refl eq_env_up_to_attrs_sym eq_env_up_to_attrs_scons : semantics.

(* CBPV value evaluation is deterministic up to choice of attributes *)
Lemma evalval_det {n} γ1 γ2 (ρ1 ρ2 : env n) V W1 W2 : 
  EvalVal γ1 ρ1 V W1 ->
  EvalVal γ2 ρ2 V W2 ->
  eq_env_up_to_attrs ρ1 ρ2 ->
  eq_up_to_attrs W1 W2.
Proof with (eauto with semantics).
  intros. generalize dependent W2. generalize dependent γ2. generalize dependent ρ2. 
  induction H; intros.
  all: try sinvert H3...
  all: sinvert H0...
Qed.

(* CBPV computation evaluation is deterministic up to choice of attributes *)
Lemma evalcomp_det {n} γ1 γ2 (ρ1 ρ2 : env n) M T1 T2 : 
  EvalComp γ1 ρ1 M T1 ->
  EvalComp γ2 ρ2 M T2 ->
  eq_env_up_to_attrs ρ1 ρ2 ->
  eq_up_to_attrs T1 T2.
Proof with (eauto with semantics).
  intros. generalize dependent T2. generalize dependent γ2. generalize dependent ρ2. 
  induction H; intros; subst.
  - sinvert H0. econstructor... 
  - sinvert H7... eapply evalval_det in H1... 
    eapply IHEvalComp1 in H8... 
    dependent destruction H8. 
    eapply IHEvalComp2 in H11...
  - sinvert H4. 
    eapply evalval_det in H...
    dependent destruction H. 
    eapply IHEvalComp in H6...
  - sinvert H0... eapply evalval_det in H3...
  - sinvert H4... eapply IHEvalComp1 in H5... 
    dependent destruction H5.
    eapply IHEvalComp2 in H6...
  - sinvert H6. eapply evalval_det in H...
    dependent destruction H.
    eapply IHEvalComp in H4...
  - sinvert H3. eapply evalval_det in H... 
  - sinvert H4; eapply evalval_det in H...
    all: sinvert H.
    eapply IHEvalComp in H7...
  - sinvert H4; eapply evalval_det in H...
    all: sinvert H.
    eapply IHEvalComp in H7...
  - sinvert H2. eapply IHEvalComp...
Qed.

(* Failure semantics, as in Definition 5.3 *)
Definition EvalValFail {n} (ρ : env n) V := 
  forall γ W ρ', eq_env_up_to_attrs ρ ρ' -> ~ EvalVal γ ρ' V W.

Definition EvalCompFail {n} (ρ : env n) M := 
  forall γ T ρ', eq_env_up_to_attrs ρ ρ' -> ~ EvalComp γ ρ' M T.

(* "Evaluation rules" for failure *)
Lemma var_fail {n} (ρ : env n) i : 
  ρ i = Absent ->
  (* ============================= *)
  EvalValFail ρ (vVar i).
Proof with (eauto with semantics).
  unfold EvalValFail. intros. intros contra. sinvert contra. 
  specialize (H0 i). rewrite H in H0. dependent destruction H0. 
  congruence.
Qed. 

Lemma inr_fail {n} (ρ : env n) V : 
  EvalValFail ρ V -> 
  (* ============================= *)
  EvalValFail ρ (vInr V).
Proof with (eauto with semantics).
  unfold EvalValFail. intros. intros contra. 
  sinvert contra. eapply H...
Qed.

Lemma inl_fail {n} (ρ : env n) V : 
  EvalValFail ρ V -> 
  (* ============================= *)
  EvalValFail ρ (vInl V).
Proof with (eauto with semantics).
  unfold EvalValFail. intros. intros contra. 
  sinvert contra. eapply H...
Qed.

Lemma pair_1_fail {n} (ρ : env n) V1 V2 : 
  EvalValFail ρ V1 -> 
  (* ============================= *)
  EvalValFail ρ (vPair V1 V2).
Proof with (eauto with semantics).
  unfold EvalValFail. intros. intros contra. 
  sinvert contra; eapply H... 
Qed.

Lemma pair_2_fail {n} (ρ : env n) V1 V2 W1 γ1 : 
  EvalVal γ1 ρ V1 W1 ->
  EvalValFail ρ V2 ->
  (* ============================= *)
  EvalValFail ρ (vPair V1 V2).
Proof with (eauto with semantics).
  unfold EvalValFail. intros. intros contra. 
  sinvert contra. eapply H0... 
Qed.

Lemma case_fail {n} ρ (V : Val n) M1 M2 :
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cCase V M1 M2).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma seq_fail {n} ρ (V : Val n) M :
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cSeq V M).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma seq_comp_fail {n} ρ (V : Val n) M :
  EvalCompFail ρ M ->
  (* ================================= *)
  EvalCompFail ρ (cSeq V M).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma split_fail {n} ρ (V : Val n) M :
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cSplit V M).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma force_fail {n} ρ (V : Val n) :
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cForce V).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma let_fail {n} ρ (M : Comp n) N :
  EvalCompFail ρ M ->
  (* ================================= *)
  EvalCompFail ρ (cLet M N).
Proof with (eauto with semantics).
  unfold EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma sub_fail {n} ρ (M : Comp n) :
  EvalCompFail ρ M ->
  (* ================================= *)
  EvalCompFail ρ (cSub M).
Proof with (eauto with semantics).
  unfold EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma ret_fail {n} ρ (V : Val n) :
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cRet V).
Proof with (eauto with semantics).
  unfold EvalCompFail, EvalValFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma app_fail {n} ρ (M : Comp n) V :
  EvalCompFail ρ M ->
  (* ================================= *)
  EvalCompFail ρ (cApp M V).
Proof with (eauto with semantics).
  unfold EvalCompFail. intros.
  intros contra. sinvert contra; eapply H...
Qed. 

Lemma app_arg_fail {n} ρ (M : Comp n) V n' m γ' ρ' M' γ1  :
  EvalComp γ1 ρ M (Closure n' m γ' ρ' M') ->
  EvalValFail ρ V ->
  (* ================================= *)
  EvalCompFail ρ (cApp M V).
Proof with (eauto with semantics).
  unfold EvalCompFail, EvalValFail. intros.
  intros contra. sinvert contra. eapply H0... 
Qed. 

Lemma ret_inversion {n} ρ (V : Val n) :
  EvalCompFail ρ (cRet V) ->
  EvalValFail ρ V. 
Proof with (eauto with semantics).
  unfold EvalCompFail, EvalValFail. intros.
  intros contra. eapply H...
Qed.

Lemma sub_inversion {n} ρ (M : Comp n) :
  EvalCompFail ρ (cSub M) ->
  EvalCompFail ρ M. 
Proof with (eauto with semantics).
  unfold EvalCompFail. intros.
  intros contra. eapply H... econstructor...
  eapply attr_vector_le_refl.
Qed.

Lemma let_bind_fail {n} ρ (M : Comp n) γ1 N W :
  EvalComp γ1 ρ M (Return W) ->
  EvalCompFail (W .: ρ) N ->
  (* ================================= *)
  EvalCompFail ρ (cLet M N).
Proof with (eauto with semantics).
  intros. unfold EvalCompFail. intros. 
  intros contra. sinvert contra.
  eapply evalcomp_det in H...
  sinvert H.
  eapply H0 in H5... 
Qed. 

Lemma force_thunk_fail {n} ρ (V : Val n) γ1 mOuter mInner γ2 ρ' M:
  EvalVal γ1 ρ V (Thunk mOuter mInner γ2 ρ' M) ->
  EvalCompFail ρ' M ->
  (* ================================= *)
  EvalCompFail ρ (cForce V).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra.
  eapply evalval_det in H...
  dependent destruction H.
  eapply H0 in H4... 
Qed.

Lemma app_closure_fail {n} ρ (V : Val n) γ1 γ2 n' m γ' ρ' M M' W :
  EvalComp γ1 ρ M (Closure n' m γ' ρ' M') ->
  EvalVal γ2 ρ V W ->
  EvalCompFail ((n' W↓ W) .: ρ') M' ->
  (* ================================= *)
  EvalCompFail ρ (cApp M V).
Proof with (eauto with semantics).
  unfold EvalValFail, EvalCompFail. intros.
  intros contra. sinvert contra.
  eapply evalcomp_det in H...
  dependent destruction H.
  eapply evalval_det in H0...
  eapply H1 in H9... 
Qed.

Lemma case_l_fail {n} ρ V (M1 M2 : Comp (S n)) γ1 W :
  EvalVal γ1 ρ V (Inl W) ->
  EvalCompFail (W .: ρ) M1 ->
  (* ================================= *)
  EvalCompFail ρ (cCase V M1 M2).
Proof with (eauto with semantics).
  intros. unfold EvalCompFail. intros. 
  intros contra. sinvert contra; eapply evalval_det in H...
  all: sinvert H.
  eapply H0 in H6...
Qed. 

Lemma case_r_fail {n} ρ V (M1 M2 : Comp (S n)) γ1 W :
  EvalVal γ1 ρ V (Inr W) ->
  EvalCompFail (W .: ρ) M2 ->
  (* ================================= *)
  EvalCompFail ρ (cCase V M1 M2).
Proof with (eauto with semantics).
  intros. unfold EvalCompFail. intros. 
  intros contra. sinvert contra; eapply evalval_det in H...
  all: sinvert H. 
  eapply H0 in H6...
Qed. 

Lemma split_pair_fail {n} ρ V (M : Comp (S (S n))) γ1 W1 W2 :
  EvalVal γ1 ρ V (Pair W1 W2) ->
  EvalCompFail (W1 .: (W2 .: ρ)) M ->
  (* ================================= *)
  EvalCompFail ρ (cSplit V M).
Proof with (eauto with semantics).
  intros. unfold EvalCompFail. intros. 
  intros contra. sinvert contra; eapply evalval_det in H...
  sinvert H. 
  eapply H0 in H5...
Qed. 

#[export]Hint Resolve
  var_fail inr_fail inl_fail pair_1_fail pair_2_fail
  case_fail seq_fail seq_comp_fail split_fail ret_fail
  force_fail let_fail app_fail app_arg_fail sub_fail 
  force_thunk_fail let_bind_fail app_closure_fail
  case_l_fail case_r_fail split_pair_fail 
  var_fail inr_fail inl_fail 
  pair_1_fail pair_2_fail : semantics.
