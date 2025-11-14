Require Export strictness.absence.cbpv.typing strictness.absence.cbpv.semtyping. 
Require Export strictness.absence.cbpv.strict_semtyping strictness.absence.cbpv.lazy_semtyping.
From Coq Require Import FunctionalExtensionality.

Lemma fundamental_lemma : forall n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A -> semtyping.SemVWt γ Γ V A) /\
  (forall M B, CWt γ Γ M B -> semtyping.SemCWt γ Γ M B).
Proof with (eauto with semtyping).
  apply Wt_mutual... 
Qed.

Theorem soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n),
  semtyping.ρ_ok ρ Γ ->
  (forall V A, VWt γ Γ V A -> exists W, EvalVal γ ρ V W) /\
  (forall M B, CWt γ Γ M B -> exists T, EvalComp γ ρ M T).
Proof with (eauto with semantics).
  intros. split; intros; apply fundamental_lemma in H0; edestruct H0; try destruct H1...
Qed.

Theorem function_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n) M A B q,
  semtyping.ρ_ok ρ Γ ->
  CWt γ Γ M (CAbs q A B) -> 
  exists mOuter mInner γInner ρ' M' HInner, 
  EvalComp γ ρ M (Closure mOuter mInner (down_env_until γInner mOuter HInner) ρ' M') /\
  forall W, semtyping.LR A W -> 
  exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ') M' T.
Proof with (eauto with semantics).
  intros. 
  eapply fundamental_lemma in H0. eapply H0 in H. 
  destruct H as [T [HEvalT HLRT]]. simpl in *.
  destruct HLRT as [mOuter [mInner [γScoped [γ' [ρ' [M' [Houter [HInner [Hγ [HT HW]]]]]]]]]]. subst.
  do 6 eexists. split... intros.
  edestruct HW as [T' [HEval HLR]]...
Qed.  

Theorem soundness_empty_context :
  (forall V A, VWt null null V A -> exists W, EvalVal null null V W) /\
  (forall M B, CWt null null M B -> exists T, EvalComp null null M T).
Proof with (eauto with semantics).
  remember ρ_ok_null as Hok. 
  eapply soundness...
Qed.

Lemma lazy_fundamental_lemma : forall n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A -> lazy_semtyping.SemVWt γ Γ V A) /\
  (forall M B, CWt γ Γ M B -> lazy_semtyping.SemCWt γ Γ M B).
Proof with (eauto with lazy_semtyping).
  apply Wt_mutual... 
Qed.

Theorem lazy_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n),
  ρ_ok γ ρ Γ n γ -> 
  forall i, (γ i = Lazy \/ γ i = Unused) ->
  (forall V A, VWt γ Γ V A -> 
    exists W, EvalVal γ (ρ <- Absent @ i) V W) /\
  (forall M B, CWt γ Γ M B -> 
    exists T, EvalComp γ (ρ <- Absent @ i) M T).
Proof with (eauto with attributes semantics).
  intros. split; intros; apply lazy_fundamental_lemma in H1...
  all: edestruct (H1 (ρ <- Absent @ i)) as [W [HEval HLR]]...
  1, 4: eapply ρ_ok_set_bot...
  1, 3: rewrite <-pad_with_same; rewrite <-down_env_same...
  1, 2: eapply attr_vector_stricter_refl.
  Unshelve. all:auto.
Qed.

Lemma strict_fundamental_lemma : forall n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A -> strict_semtyping.SemVWt γ Γ V A) /\
  (forall M B, CWt γ Γ M B -> strict_semtyping.SemCWt γ Γ M B).
Proof with (eauto with strict_semtyping).
  apply Wt_mutual... 
Qed.

Theorem strict_explosion : forall n (γ : attrs n) (Γ : context n) (ρ : env n) i,
  ρ_not_ok γ ρ Γ n i ltac:(auto) -> 
  (forall V A, VWt γ Γ V A -> EvalValFail ρ V) /\
  (forall M A, CWt γ Γ M (CF A) -> EvalCompFail ρ M).
Proof with (eauto with attributes semantics).
  intros. split; intros; apply strict_fundamental_lemma in H0... 
  all: edestruct (H0 ρ n i ltac:(auto))...
   eapply H1 in H. destruct H. eapply H.
   unfold non_func. intros. congruence.
Qed.