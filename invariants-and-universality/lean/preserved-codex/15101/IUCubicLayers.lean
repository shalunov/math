import IUCubicCore

/-!
# The three actual layers and their bracket

We use the derived space with its ordinary submodule structure. The third
lower central space is a submodule of it, so that both successive quotients
are literal quotients. Only the choice of the vector-space splittings and
the central correction depends on complements.
-/

noncomputable section
namespace IUCubic

universe u v

/-- Vanishing of all fourfold left-normed brackets. -/
def ClassLEThree (L : Type v) [LieRing L] : Prop :=
  ∀ x y z t : L, ⁅⁅⁅x, y⁆, z⁆, t⁆ = 0

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

/-- The derived space L′. -/
def derived : Submodule K L :=
  Submodule.span K (Set.range fun p : L × L => ⁅p.1, p.2⁆)

/-- The commutator, viewed in the derived space. -/
def comm (x y : L) : derived K L :=
  ⟨⁅x, y⁆, Submodule.subset_span ⟨(x, y), rfl⟩⟩

/-- The lower central term [L′, L] as a subspace of L′. -/
def third : Submodule K (derived K L) :=
  Submodule.span K (Set.range fun p : derived K L × L => comm K L p.1.val p.2)

/-- The iterated bracket, viewed in L³. -/
def iter (d : derived K L) (y : L) : third K L :=
  ⟨comm K L d.val y, Submodule.subset_span ⟨(d, y), rfl⟩⟩

abbrev firstLayer := L ⧸ derived K L
abbrev middleLayer := (derived K L) ⧸ third K L

private theorem central_iter (h : ClassLEThree L) (d : derived K L) (x y : L) :
    ⁅⁅d.val, x⁆, y⁆ = 0 := by
  obtain ⟨d, hd⟩ := d
  change ⁅⁅d, x⁆, y⁆ = 0
  induction hd using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨⟨a, b⟩, rfl⟩ := he
    exact h a b x y
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_lie, add_lie, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_lie, smul_lie, ha, smul_zero]

theorem third_central (h : ClassLEThree L) (z : third K L) (x : L) :
    ⁅z.val.val, x⁆ = 0 := by
  obtain ⟨z, hz⟩ := z
  change ⁅z.val, x⁆ = 0
  induction hz using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨⟨d, y⟩, rfl⟩ := he
    exact central_iter K L h d y x
  | zero => simp
  | add _ _ _ _ ha hb => rw [Submodule.coe_add, add_lie, ha, hb, add_zero]
  | smul _ _ _ ha => rw [Submodule.coe_smul_of_tower, smul_lie, ha, smul_zero]

theorem derived_commute (h : ClassLEThree L) (d d' : derived K L) :
    ⁅d.val, d'.val⁆ = 0 := by
  obtain ⟨e, he⟩ := d'
  change ⁅d.val, e⁆ = 0
  induction he using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hm
    change ⁅d.val, ⁅x, y⁆⁆ = 0
    rw [leibniz_lie, central_iter K L h d x y, ← lie_skew x, central_iter K L h d y x,
      neg_zero, add_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]

section Complement
variable {K} {X : Type v} [AddCommGroup X] [Module K X] (p : Submodule K X)

private def coords : X ≃ₗ[K] (X ⧸ p) × p :=
  let q := p.exists_isCompl.choose
  let h : IsCompl p q := p.exists_isCompl.choose_spec
  (((p.quotientEquivOfIsCompl q h).prodCongr (LinearEquiv.refl K p)).trans
    (q.prodEquivOfIsCompl p h.symm)).symm

private theorem coords_fst (x : X) : (coords p x).1 = p.mkQ x := by
  obtain ⟨⟨v, d⟩, rfl⟩ := (coords p).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  let q := p.exists_isCompl.choose
  let h : IsCompl p q := p.exists_isCompl.choose_spec
  change v = p.mkQ ((p.quotientEquivOfIsCompl q h v).val + d.val)
  rw [map_add, Submodule.mkQ_apply, Submodule.mk_quotientEquivOfIsCompl_apply,
    Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).mpr d.property, add_zero]

private theorem coords_sub (d : p) : coords p d.val = (0, d) := by
  apply (coords p).eq_symm_apply.mp
  let q := p.exists_isCompl.choose
  let h : IsCompl p q := p.exists_isCompl.choose_spec
  change d.val = (p.quotientEquivOfIsCompl q h 0).val + d.val
  rw [map_zero, Submodule.coe_zero, zero_add]

end Complement

private def layerMap : L ≃ₗ[K] firstLayer K L × middleLayer K L × third K L :=
  (coords (derived K L)).trans ((LinearEquiv.refl K _).prodCongr (coords (third K L)))

private theorem layerMap_fst (x : L) : (layerMap K L x).1 = (derived K L).mkQ x :=
  coords_fst _ x

private theorem layerMap_der (d : derived K L) :
    layerMap K L d.val = (0, coords (third K L) d) := by
  unfold layerMap
  rw [LinearEquiv.trans_apply, coords_sub]
  rfl

private theorem layerMap_third (z : third K L) :
    layerMap K L z.val.val = (0, 0, z) := by
  rw [layerMap_der, coords_sub]

private def vLift : firstLayer K L →ₗ[K] L :=
  (layerMap K L).symm.toLinearMap.comp (LinearMap.inl K _ _)

private def dLift : middleLayer K L →ₗ[K] derived K L :=
  (coords (third K L)).symm.toLinearMap.comp (LinearMap.inl K _ _)

private theorem layerMap_vLift (v : firstLayer K L) :
    layerMap K L (vLift K L v) = (v, 0, 0) :=
  (layerMap K L).apply_symm_apply (v, 0, 0)

private theorem layerMap_dLift (w : middleLayer K L) :
    layerMap K L (dLift K L w).val = (0, w, 0) := by
  rw [layerMap_der]
  exact congrArg (fun p => ((0 : firstLayer K L), p))
    ((coords (third K L)).apply_symm_apply (w, 0))

private theorem decompose (x : L) :
    x = vLift K L (layerMap K L x).1 + (dLift K L (layerMap K L x).2.1).val +
      (layerMap K L x).2.2.val.val := by
  apply (layerMap K L).injective
  rw [map_add, map_add, layerMap_vLift, layerMap_dLift, layerMap_third]
  simp

private def commMap : L →ₗ[K] L →ₗ[K] L :=
  LinearMap.mk₂ K (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

private def β₀ : firstLayer K L →ₗ[K] firstLayer K L →ₗ[K] middleLayer K L :=
  ((commMap K L).compl₁₂ (vLift K L) (vLift K L)).compr₂
    ((LinearMap.fst K _ _).comp ((LinearMap.snd K _ _).comp (layerMap K L).toLinearMap))

private def F₀ : firstLayer K L →ₗ[K] firstLayer K L →ₗ[K] third K L :=
  ((commMap K L).compl₁₂ (vLift K L) (vLift K L)).compr₂
    ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp (layerMap K L).toLinearMap))

private def τ₀ : middleLayer K L →ₗ[K] firstLayer K L →ₗ[K] third K L :=
  ((commMap K L).compl₁₂ ((derived K L).subtype.comp (dLift K L)) (vLift K L)).compr₂
    ((LinearMap.snd K _ _).comp ((LinearMap.snd K _ _).comp (layerMap K L).toLinearMap))

private theorem layerMap_vv (v v' : firstLayer K L) :
    layerMap K L ⁅vLift K L v, vLift K L v'⁆ = (0, β₀ K L v v', F₀ K L v v') := by
  refine Prod.ext ?_ rfl
  have h := congrArg Prod.fst (layerMap_der K L (comm K L (vLift K L v) (vLift K L v')))
  exact h

private theorem layerMap_dv (w : middleLayer K L) (v : firstLayer K L) :
    layerMap K L ⁅(dLift K L w).val, vLift K L v⁆ = (0, 0, τ₀ K L w v) := by
  have h := layerMap_third K L (iter K L (dLift K L w) (vLift K L v))
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun p => p.2.1) h
  exact Prod.ext h₁ (Prod.ext h₂ rfl)

private theorem layerMap_br (h : ClassLEThree L) (x y : L) :
    layerMap K L ⁅x, y⁆ =
      (0, β₀ K L (layerMap K L x).1 (layerMap K L y).1,
        F₀ K L (layerMap K L x).1 (layerMap K L y).1 +
        τ₀ K L (layerMap K L x).2.1 (layerMap K L y).1 -
        τ₀ K L (layerMap K L y).2.1 (layerMap K L x).1) := by
  have hc (a : L) (z : third K L) : ⁅a, z.val.val⁆ = 0 := by
    rw [← lie_skew, third_central K L h, neg_zero]
  have aux (v v' : firstLayer K L) (d d' : derived K L) (z z' : third K L) :
      ⁅vLift K L v + d.val + z.val.val, vLift K L v' + d'.val + z'.val.val⁆ =
      ⁅vLift K L v, vLift K L v'⁆ + ⁅d.val, vLift K L v'⁆ - ⁅d'.val, vLift K L v⁆ := by
    rw [add_lie, third_central K L h, add_zero, lie_add, hc, add_zero, lie_add, add_lie,
      add_lie, derived_commute K L h, add_zero, sub_eq_add_neg, lie_skew]
  conv_lhs => rw [decompose K L x, decompose K L y]
  rw [aux, map_sub, map_add, layerMap_vv, layerMap_dv, layerMap_dv]
  simp

private theorem span_β₀ (h : ClassLEThree L) :
    Submodule.span K (Set.range fun p : firstLayer K L × firstLayer K L =>
      β₀ K L p.1 p.2) = ⊤ := by
  let S := Submodule.span K (Set.range fun p : firstLayer K L × firstLayer K L =>
    β₀ K L p.1 p.2)
  have all (d : L) (hd : d ∈ derived K L) : (layerMap K L d).2.1 ∈ S := by
    induction hd using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨⟨x, y⟩, rfl⟩ := he
      rw [layerMap_br K L h]
      exact Submodule.subset_span ⟨((layerMap K L x).1, (layerMap K L y).1), rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul a _ _ ha => rw [map_smul]; exact S.smul_mem a ha
  apply top_unique
  intro w _
  have hw := all _ (dLift K L w).property
  rw [layerMap_dLift] at hw
  exact hw

/-- A splitting with the actual associated graded pieces, in all characteristics. -/
def canonicalSplit (h : ClassLEThree L) :
    Split K L (firstLayer K L) (middleLayer K L) (third K L) where
  e := layerMap K L
  β := β₀ K L
  τ := τ₀ K L
  F := F₀ K L
  span_β := span_β₀ K L h
  br := layerMap_br K L h

variable (h : ClassLEThree L)

theorem canonical_first (x : L) :
    ((canonicalSplit K L h).e x).1 = (derived K L).mkQ x :=
  layerMap_fst K L x

theorem canonical_derived (d : derived K L) :
    ((canonicalSplit K L h).e d.val).1 = 0 ∧
    ((canonicalSplit K L h).e d.val).2.1 = (third K L).mkQ d := by
  change (layerMap K L d.val).1 = 0 ∧ (layerMap K L d.val).2.1 = _
  rw [layerMap_der]
  exact ⟨rfl, coords_fst _ _⟩

theorem canonical_third (z : third K L) :
    (canonicalSplit K L h).e z.val.val = (0, 0, z) :=
  layerMap_third K L z

/-- The map on the first quotient is the induced bracket. -/
theorem canonical_β (x y : L) :
    (canonicalSplit K L h).β ((derived K L).mkQ x) ((derived K L).mkQ y) =
      (third K L).mkQ (comm K L x y) := by
  have eq := (canonical_derived K L h (comm K L x y)).2
  change ((canonicalSplit K L h).e ⁅x, y⁆).2.1 = _ at eq
  rw [(canonicalSplit K L h).br, canonical_first, canonical_first] at eq
  exact eq

/-- The mixed bracket is induced on the middle and first quotients. -/
theorem canonical_τ (d : derived K L) (y : L) :
    (canonicalSplit K L h).τ ((third K L).mkQ d) ((derived K L).mkQ y) =
      iter K L d y := by
  have eq := canonical_third K L h (iter K L d y)
  change (canonicalSplit K L h).e ⁅d.val, y⁆ = _ at eq
  rw [(canonicalSplit K L h).br, (canonical_derived K L h d).1,
    (canonical_derived K L h d).2, canonical_first] at eq
  simpa using congrArg (fun p => p.2.2) eq

theorem canonical_span_τ :
    Submodule.span K (Set.range fun p : middleLayer K L × firstLayer K L =>
      (canonicalSplit K L h).τ p.1 p.2) = ⊤ := by
  let S := Submodule.span K (Set.range fun p : middleLayer K L × firstLayer K L =>
    (canonicalSplit K L h).τ p.1 p.2)
  apply top_unique
  rintro ⟨z, hz⟩ htop
  clear htop
  change (⟨z, hz⟩ : third K L) ∈ S
  induction hz using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨⟨d, y⟩, rfl⟩ := he
    exact Submodule.subset_span ⟨((third K L).mkQ d, (derived K L).mkQ y),
      canonical_τ K L h d y⟩
  | zero => exact S.zero_mem
  | add _ _ _ _ ha hb => exact S.add_mem ha hb
  | smul a _ _ ha => exact S.smul_mem a ha

/-- Evaluation on arbitrary representatives proves that the chosen complements
do not change the scalar cubic tensor. -/
theorem canonical_T (χ : Module.Dual K (third K L)) (x y t : L) :
    T (canonicalSplit K L h).β (canonicalSplit K L h).τ χ
      ((derived K L).mkQ x) ((derived K L).mkQ y) ((derived K L).mkQ t) =
      χ (iter K L (comm K L x y) t) := by
  rw [T, canonical_β, canonical_τ]


/-! Mathlib numbers the lower central series starting at 0 for the whole algebra. -/

open LieModule (lowerCentralSeries)

theorem derived_eq_lowerCentralSeries :
    derived K L = (lowerCentralSeries K L L 1).toSubmodule := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span', derived]
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨a, LieSubmodule.mem_top _, b, LieSubmodule.mem_top _, rfl⟩
  · rintro ⟨a, _, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩

theorem third_eq_lowerCentralSeries :
    (third K L).map (derived K L).subtype = (lowerCentralSeries K L L 2).toSubmodule := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm,
    LieSubmodule.lieIdeal_oper_eq_linear_span', third, Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨_, ⟨⟨d, y⟩, rfl⟩, rfl⟩
    refine ⟨d.val, ?_, y, LieSubmodule.mem_top _, rfl⟩
    rw [← LieSubmodule.mem_toSubmodule, ← derived_eq_lowerCentralSeries]
    exact d.property
  · rintro ⟨d, hd, y, _, rfl⟩
    rw [← LieSubmodule.mem_toSubmodule, ← derived_eq_lowerCentralSeries] at hd
    exact ⟨_, ⟨(⟨d, hd⟩, y), rfl⟩, rfl⟩

theorem classLEThree_iff :
    ClassLEThree L ↔ lowerCentralSeries K L L 3 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm, LieSubmodule.lie_eq_bot_iff]
  constructor
  · intro h' z hz x _
    rw [← LieSubmodule.mem_toSubmodule, ← third_eq_lowerCentralSeries] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    exact third_central K L h' ⟨d, hd⟩ x
  · intro h' x y z t
    apply h' _ _ t (LieSubmodule.mem_top _)
    rw [← LieSubmodule.mem_toSubmodule, ← third_eq_lowerCentralSeries]
    exact ⟨_, (iter K L (comm K L x y) z).property, rfl⟩

end IUCubic
