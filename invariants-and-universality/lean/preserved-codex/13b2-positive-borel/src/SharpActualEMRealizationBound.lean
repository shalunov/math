import SharpActualEMRealizingLevel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Pool every realized diagram at a fixed mark and parameter, before
choosing the point or its realizing level. -/
theorem sharp_actual_em_realization_pool (V : ZFCModel.{0}) (A γ : V.obj) :
    ∃ D, ∀ σ τ L M i, sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i →
      V.mem (sharpEMWordWitness V γ σ τ L M) D := by
  obtain ⟨B,pp⟩ := sharp_actual_em_paired_pool V
  obtain ⟨Q,wp⟩ := sharp_actual_em_word_pool V A γ
  obtain ⟨T,tt⟩ := V.cartesian Q Q
  obtain ⟨H,ht⟩ := V.cartesian B T
  obtain ⟨D,dt⟩ := V.cartesian (V.pair γ γ) H
  refine ⟨D,fun σ τ L M i pi => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pair,_,_,_,_,⟨_,m⟩,⟨_,_,_,f,_,l⟩,_,_,_,t,_,r⟩ :=
    sharp_actual_em_word_rows_iff.mp pi
  have p := pp _ _ _ _ (sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,pair⟩)
  have q := (tt (V.ordered L M)).mpr ⟨_,_,wp _ _ _ _ _ _ _ _ _ _ _ _ m f l,
    wp _ _ _ _ _ _ _ _ _ _ _ _ m t r,rfl⟩
  have h := (ht (V.ordered (V.ordered σ τ) (V.ordered L M))).mpr ⟨_,_,p,q,rfl⟩
  exact (dt _).mpr ⟨γ,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h,rfl⟩

private def emRealizationAt (V : ZFCModel.{0}) (A d u : V.obj) : Prop :=
  ∃ w i γ h p e σ τ L M W,
    d = V.ordered w i ∧ w = V.ordered γ h ∧ h = V.ordered p e ∧
    p = V.ordered σ τ ∧ e = V.ordered L M ∧
    sharpEMRealizingLevel V A γ σ τ L M i u W

private theorem emRealizationAtDef :
    sharpEMUniform (fun V s => emRealizationAt V (s 2) (s 1) (s 0)) := by
  unfold emRealizationAt sharpEMRealizingLevel
  repeat first | apply sharp_actual_em_uniform_word_rows | apply sharpEMUniform.orderedEq
               | apply sharpEMUniform.both | apply sharpEMUniform.some

private theorem emRealizationAtIff {V : ZFCModel.{0}} {A γ σ τ L M i u : V.obj} :
    emRealizationAt V A (V.ordered (sharpEMWordWitness V γ σ τ L M) i) u ↔
      ∃ W, sharpEMRealizingLevel V A γ σ τ L M i u W := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,W,eq,ew,eh,ep,ee,rows⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ew
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eh
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ep
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ee
    exact ⟨W,rows⟩
  · rintro ⟨W,rows⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,W,rfl,rfl,rfl,rfl,rfl,rows⟩

/-- A single upper bound for the realizing caps of all low points of
all realized words. Each realization retains its actual marked level. -/
theorem sharp_actual_em_realization_bound (V : ZFCModel.{0}) (A γ k : V.obj) (ok : V.Ordinal k) :
    ∃ l, V.Ordinal l ∧ V.mem k l ∧ ∀ σ τ L M i, V.mem i k →
      sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i →
      ∃ u W, V.mem u l ∧ sharpEMRealizingLevel V A γ σ τ L M i u W := by
  obtain ⟨D,pool⟩ := sharp_actual_em_realization_pool V A γ
  obtain ⟨P,prod⟩ := V.cartesian D k
  obtain ⟨φ,sat⟩ := emRealizationAtDef
  obtain ⟨r,orr,search⟩ := sharp_actual_em_bound_search P (emRealizationAt V A)
    ⟨φ,V.env A,fun d u => sat V (push u (push d (V.env A)))⟩
  obtain ⟨l,ol,kl,rl⟩ := sharp_actual_em_receiver_above_two (J := V.Ordinal)
    (fun _ o => o) (fun b ob => ⟨V.succ b,sharp_em_succ_ordinal ob,
      (V.mem_succ _ _).mpr (.inr rfl)⟩) ok orr
  refine ⟨l,ol,kl,?_⟩
  intro σ τ L M i ik pi
  have member := (prod (V.ordered (sharpEMWordWitness V γ σ τ L M) i)).mpr
    ⟨_,_,pool _ _ _ _ _ pi,ik,rfl⟩
  obtain ⟨u,W,rows⟩ := sharp_actual_em_realizing_level.mp pi
  obtain ⟨_,_,_,_,cut⟩ := rows.cut
  obtain ⟨v,vr,found⟩ := search _ member ⟨u,cut.1.1,emRealizationAtIff.mpr ⟨W,rows⟩⟩
  obtain ⟨U,real⟩ := emRealizationAtIff.mp found
  exact ⟨v,U,ol.1 _ rl _ vr,real⟩

end IU13B2.Dyadic.InternalTree.Loom
