module
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Algebra.Group.Commute.Hom
public import RigidAffineChangeLaw
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Tactic.Group
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import PrintedLocallyFiniteModels
public import OddOrbitFullGroup
import all OddOrbitFull
import all SharpRepairPhysicalAccount
public import Mathlib.Analysis.SpecificLimits.Basic
import all PrintedLocallyFiniteModels
public section
open Function MeasureTheory Filter Set Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
noncomputable section
section Supports
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableEq X] (μ : Measure X)

local notation "AA" => PhysicalAEAuto μ μ
local instance physicalGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

def movedPoints (w : AA) : Set X := {x | w.forward x≠x}

omit [SecondCountableTopology X] in
theorem measurableSet_movedPoints (w : AA) : MeasurableSet (movedPoints μ w) :=
  (measurableSet_eq_fun w.forward.measurable measurable_id).compl

omit [MeasurableEq X] [SecondCountableTopology X] in
private theorem forwardPreserves (w : AA) : MeasurePreserving (w.forward:X→X) μ μ :=
  ⟨w.forward.measurable,w.map_forward⟩

omit [MeasurableEq X] [SecondCountableTopology X] in
private theorem inversePreserves (w : AA) : MeasurePreserving (w.inverse:X→X) μ μ :=
  ⟨w.inverse.measurable,w.map_inverse⟩

omit [MeasurableEq X] in
theorem physical_forward_mul_ae (a b : AA) :
    ((a*b).forward:X→X)=ᵐ[μ] a.forward∘b.forward :=
  PhysicalAEAuto.compose_forward Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl a b

omit [MeasurableEq X] in
theorem physical_forward_one_ae : ((1:AA).forward:X→X)=ᵐ[μ]id :=
  AEEqFun.coeFn_mk _ _

omit [MeasurableEq X] in
theorem physical_forward_inv (a : AA) : (a⁻¹).forward=a.inverse := by
  apply AEEqFun.ext
  have h := physical_forward_mul_ae μ a⁻¹ a
  rw [inv_mul_cancel] at h
  have he := ((physical_forward_one_ae μ).symm.trans h).comp_tendsto
    (inversePreserves μ a).quasiMeasurePreserving.tendsto_ae
  filter_upwards [he,a.fwd_inv] with x hh hx
  change a.inverse x=(a⁻¹).forward (a.forward (a.inverse x)) at hh
  change a.forward (a.inverse x)=x at hx
  rw [hx] at hh
  exact hh.symm

omit [MeasurableEq X] [SecondCountableTopology X] in
theorem physical_forward_ext (a b : AA) (h : (a.forward:X→X)=ᵐ[μ]b.forward) : a=b := by
  have h0 : a.forward=b.forward := AEEqFun.ext h
  have h1 := a.inv_fwd.comp_tendsto (inversePreserves μ b).quasiMeasurePreserving.tendsto_ae
  have hi : a.inverse=b.inverse := by
    apply AEEqFun.ext
    filter_upwards [h1,b.fwd_inv] with x ei ef
    change a.inverse (a.forward (b.inverse x))=b.inverse x at ei
    change b.forward (b.inverse x)=x at ef
    rwa [h0,ef] at ei
  cases a
  cases b
  cases h0
  cases hi
  rfl

omit [MeasurableEq X] in
theorem movedPoints_null_iff (a : AA) : μ (movedPoints μ a)=0 ↔ a=1 := by
  rw [measure_eq_zero_iff_ae_notMem]
  constructor
  · intro h
    apply physical_forward_ext
    refine (EventuallyEq.trans ?_ (physical_forward_one_ae μ).symm)
    filter_upwards [h] with x hx
    exact not_not.1 hx
  · rintro rfl
    filter_upwards [physical_forward_one_ae μ] with x hx n
    exact n hx

omit [MeasurableEq X] [SecondCountableTopology X] in
theorem forward_preimage_movedPoints (a : AA) :
    (a.forward:X→X)⁻¹' (movedPoints μ a)=ᵐ[μ] movedPoints μ a := by
  have h := a.inv_fwd.comp_tendsto (forwardPreserves μ a).quasiMeasurePreserving.tendsto_ae
  filter_upwards [h,a.inv_fwd] with x hx hxx
  change a.inverse (a.forward (a.forward x))=a.forward x at hx
  change a.inverse (a.forward x)=x at hxx
  apply propext
  change a.forward (a.forward x)≠a.forward x ↔ a.forward x≠x
  constructor
  · contrapose!
    exact fun h => congrArg (a.forward:X→X) h
  · contrapose!
    intro h0
    rw [h0,hxx] at hx
    exact hx.symm

omit [MeasurableEq X] in
theorem movedPoints_inverse (a : AA) : movedPoints μ a⁻¹=ᵐ[μ]movedPoints μ a := by
  filter_upwards [a.inv_fwd,a.fwd_inv] with x h1 h2
  change a.inverse (a.forward x)=x at h1
  change a.forward (a.inverse x)=x at h2
  apply propext
  change (a⁻¹).forward x≠x ↔ a.forward x≠x
  rw [physical_forward_inv μ a]
  exact ⟨fun h h0 => h (by rwa [h0] at h1),fun h h0 => h (by rwa [h0] at h2)⟩

omit [MeasurableEq X] in
theorem commute_of_ae_disjoint_movedPoints (a b : AA)
    (h : μ ((movedPoints μ a)∩(movedPoints μ b))=0) : Commute a b := by
  apply physical_forward_ext
  have overlap := measure_eq_zero_iff_ae_notMem.1 h
  have aOverlap := (forwardPreserves μ a).quasiMeasurePreserving.tendsto_ae.eventually overlap
  have bOverlap := (forwardPreserves μ b).quasiMeasurePreserving.tendsto_ae.eventually overlap
  filter_upwards [physical_forward_mul_ae μ a b,physical_forward_mul_ae μ b a,
    overlap,aOverlap,bOverlap,forward_preimage_movedPoints μ a,forward_preimage_movedPoints μ b]
    with x e1 e2 h hA hB ha hb
  change (a*b).forward x=a.forward (b.forward x) at e1
  change (b*a).forward x=b.forward (a.forward x) at e2
  rw [e1,e2]
  change (a.forward (a.forward x)≠a.forward x)=(a.forward x≠x) at ha
  change (b.forward (b.forward x)≠b.forward x)=(b.forward x≠x) at hb
  by_cases ax : a.forward x=x
  · by_cases bx : b.forward x=x
    · simp only [ax,bx]
    · have hh : a.forward (b.forward x)=b.forward x := by
        by_contra! q
        exact hB ⟨q,show b.forward (b.forward x)≠b.forward x from hb.symm ▸ bx⟩
      rw [ax,hh]
  · have bx : b.forward x=x := by
      by_contra! q
      exact h ⟨ax,q⟩
    have hh : b.forward (a.forward x)=a.forward x := by
      by_contra! q
      exact hA ⟨show a.forward (a.forward x)≠a.forward x from ha.symm ▸ ax,q⟩
    rw [bx,hh]

omit [MeasurableEq X] in
theorem physical_forward_conj_ae (a b : AA) :
    ((a*b*a⁻¹).forward:X→X)=ᵐ[μ] a.forward∘b.forward∘a.inverse := by
  have h := (physical_forward_mul_ae μ a b).comp_tendsto (inversePreserves μ a).quasiMeasurePreserving.tendsto_ae
  have hc := physical_forward_mul_ae μ (a*b) a⁻¹
  rw [physical_forward_inv μ a] at hc
  exact hc.trans h

omit [MeasurableEq X] in
theorem movedPoints_conj (a b : AA) :
    movedPoints μ (a*b*a⁻¹)=ᵐ[μ] (a.inverse:X→X)⁻¹' (movedPoints μ b) := by
  have e := physical_forward_conj_ae μ a b
  have hB := a.inv_fwd.comp_tendsto ((forwardPreserves μ b).comp (inversePreserves μ a)).quasiMeasurePreserving.tendsto_ae
  have hA := a.inv_fwd.comp_tendsto (inversePreserves μ a).quasiMeasurePreserving.tendsto_ae
  filter_upwards [e,hB,hA,a.fwd_inv] with x he hb ha hx
  change (a*b*a⁻¹).forward x=a.forward (b.forward (a.inverse x)) at he
  change a.inverse (a.forward (b.forward (a.inverse x)))=b.forward (a.inverse x) at hb
  change a.inverse (a.forward (a.inverse x))=a.inverse x at ha
  change a.forward (a.inverse x)=x at hx
  apply propext
  change (a*b*a⁻¹).forward x≠x ↔ b.forward (a.inverse x)≠a.inverse x
  constructor
  · intro ne eq
    exact ne (he.trans ((congrArg (a.forward:X→X) eq).trans hx))
  · intro ne eq
    have fe := he.symm.trans (eq.trans hx.symm)
    exact ne (hb.symm.trans ((congrArg (a.inverse:X→X) fe).trans ha))

end Supports
#print axioms movedPoints_null_iff
#print axioms commute_of_ae_disjoint_movedPoints
#print axioms movedPoints_conj
section SeparatingMoves
open MeasurableSpace
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X]
  {μ : Measure X} {f : X→X} (mf : Measurable f)

include mf in
/-- Separate a positive set of moved points from its image by a physical
Borel readout. This uses countable separation, not a pointwise orbit choice. -/
theorem positive_separated_submove {A : Set X} (mA : MeasurableSet A)
    (h : 0<μ (A∩{x | f x≠x})) :
    ∃ C : Set X, MeasurableSet C ∧ C⊆A ∧ 0<μ C ∧ Disjoint C (f⁻¹' C) := by
  classical
  obtain ⟨e,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated (α:=X)
  let E (j : ℕ×Bool) : Set X := A∩{x | e x j.1=j.2 ∧ e (f x) j.1≠j.2}
  have mE (j : ℕ×Bool) : MeasurableSet (E j) := by
    refine mA.inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun ((measurable_pi_apply j.1).comp me) measurable_const
    · exact (measurableSet_eq_fun ((measurable_pi_apply j.1).comp (me.comp mf)) measurable_const).compl
  have cv : A∩{x | f x≠x} ⊆ ⋃ j,E j := by
    intro x hx
    have diff : ∃ n, e (f x) n≠e x n := by
      by_contra! h0
      exact hx.2 (ie (funext h0))
    obtain ⟨n,hn⟩ := diff
    exact mem_iUnion.2 ⟨(n,e x n),hx.1,rfl,hn⟩
  obtain ⟨j,hj⟩ : ∃ j,0<μ (E j) := by
    by_contra! h0
    have hh : μ (⋃ j,E j)=0 := measure_iUnion_null_iff.2 (fun j => le_bot_iff.mp (h0 j))
    exact h.ne' (measure_mono_null cv hh)
  refine ⟨E j,mE j,inter_subset_left,hj,Set.disjoint_left.2 ?_⟩
  intro x hx hy
  exact hx.2.2 hy.2.1

end SeparatingMoves

section InvolutionCuts
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance physicalGroupCuts : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

theorem forward_square_one_ae (a : AA) (hInv : a*a=1) :
    ((a.forward:X→X)∘a.forward)=ᵐ[μ]id := by
  have h := physical_forward_mul_ae μ a a
  rw [hInv] at h
  exact h.symm.trans (physical_forward_one_ae μ)

/-- Cutting a physical involution by an invariant Borel set gives
an actual measure-preserving a.e. involution. Its support is the
literal intersection of the parent support and the given set. -/
theorem cut_physical_involution (a : AA) (aInv : a*a=1)
    {C : Set X} (mC : MeasurableSet C) (iC : (a.forward:X→X)⁻¹' C=ᵐ[μ]C) :
    ∃ b : AA, b*b=1 ∧ (b.forward:X→X)=ᵐ[μ](by classical exact C.piecewise a.forward id) ∧
      movedPoints μ b=ᵐ[μ]C∩movedPoints μ a := by
  classical
  let F := (a.forward:X→X)
  let s := C.piecewise F id
  have ms : Measurable s := a.forward.measurable.piecewise mC measurable_id
  have sp : MeasurePreserving s μ μ := by
    refine ⟨ms,?_⟩
    ext Z mZ
    rw [Measure.map_apply ms mZ]
    have mFZ : MeasurableSet (F ⁻¹' (Z∩C)) := a.forward.measurable (mZ.inter mC)
    have ef : s⁻¹' Z =ᵐ[μ] (F⁻¹' (Z∩C)) ∪ (Z\C) := by
      filter_upwards [iC] with x hx
      apply propext
      change (s x∈Z) ↔ ((F x∈Z∧F x∈C)∨(x∈Z∧x∉C))
      have hx' : (F x∈C)=(x∈C) := hx
      rw [hx']
      by_cases h : x∈C <;> simp [s,h]
    have hd : AEDisjoint μ (F⁻¹' (Z∩C)) (Z\C) := by
      change μ ((F⁻¹' (Z∩C))∩(Z\C))=0
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [iC] with x hx h
      have hc : (F x∈C)=(x∈C) := hx
      exact h.2.2 (hc ▸ h.1.2)
    rw [measure_congr ef,measure_union₀ (mZ.diff mC).nullMeasurableSet hd,
      (forwardPreserves μ a).measure_preimage (mZ.inter mC).nullMeasurableSet,
      measure_inter_add_sdiff _ mC]
  have si : (s∘s:X→X)=ᵐ[μ]id := by
    filter_upwards [forward_square_one_ae μ a aInv,iC] with x hi hc
    change F (F x)=x at hi
    have hh : (F x∈C)=(x∈C) := hc
    by_cases h : x∈C
    · have h' : F x∈C := hh.symm ▸ h
      change s (s x)=x
      change (C.piecewise F id) ((C.piecewise F id) x)=x
      rw [Set.piecewise_eq_of_mem _ _ _ h,Set.piecewise_eq_of_mem _ _ _ h',hi]
    · change s (s x)=x
      simp [s,h]
  obtain ⟨b,bF,bI⟩ := auto_from_joint_physical_maps
    (μ:=μ) (ν:=μ) Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
      s s ms ms sp.map_eq sp.map_eq (si.mono fun _ h => ⟨h,h⟩)
  refine ⟨b,?_,bF,?_⟩
  · apply physical_forward_ext
    have h := (bF.comp_tendsto (forwardPreserves μ b).quasiMeasurePreserving.tendsto_ae)
    apply (physical_forward_mul_ae μ b b).trans
    apply EventuallyEq.trans _ (physical_forward_one_ae μ).symm
    filter_upwards [h,bF,si] with x h1 h2 h3
    change b.forward (b.forward x)=s (b.forward x) at h1
    change s (s x)=x at h3
    exact h1.trans ((congrArg s h2).trans h3)
  · filter_upwards [bF] with x hx
    apply propext
    change b.forward x≠x ↔ x∈C∧F x≠x
    rw [hx]
    by_cases h : x∈C <;> simp [s,h]

end InvolutionCuts
#print axioms positive_separated_submove
#print axioms cut_physical_involution

section AlgebraicSignature
variable {K L : Type*} [Group K] [Group L]

/-- Fremlin–Eigen's purely group-theoretic sets at an involution. -/
def dyeD (v t : K) : Prop :=
    t*t=1 ∧ Commute t v ∧ ∀ z : K, Commute z v → Commute (z*t*z⁻¹) t

def dyeE (v t : K) : Prop := ∀ z : K, dyeD v z → Commute t z

def dyeF (v t : K) : Prop := ∃ z : K, dyeE v z ∧ z*z=t

def dyeG (v t : K) : Prop := ∀ z : K, dyeF v z → Commute t z

private theorem dyeD_equiv (e : K≃*L) (v t : K) : dyeD (e v) (e t) ↔ dyeD v t := by
  constructor
  · rintro ⟨h,c,k⟩
    refine ⟨e.injective (by simpa only [map_mul,map_one] using h), (commute_map_iff e.injective).1 c, ?_⟩
    intro z zc
    apply (commute_map_iff e.injective).1
    simpa only [map_mul,map_inv] using k (e z) ((commute_map_iff e.injective).2 zc)
  · rintro ⟨h,c,k⟩
    refine ⟨by rw [← map_mul,h,map_one],(commute_map_iff e.injective).2 c,?_⟩
    intro z zc
    obtain ⟨z,rfl⟩ := e.surjective z
    simpa only [map_mul,map_inv] using (commute_map_iff e.injective).2
      (k z ((commute_map_iff e.injective).1 zc))

private theorem dyeE_equiv (e : K≃*L) (v t : K) : dyeE (e v) (e t) ↔ dyeE v t := by
  constructor
  · intro h z hz
    exact (commute_map_iff e.injective).1 (h _ ((dyeD_equiv e v z).2 hz))
  · intro h z hz
    obtain ⟨z,rfl⟩ := e.surjective z
    exact (commute_map_iff e.injective).2 (h _ ((dyeD_equiv e v z).1 hz))

private theorem dyeF_equiv (e : K≃*L) (v t : K) : dyeF (e v) (e t) ↔ dyeF v t := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨z,rfl⟩ := e.surjective z
    exact ⟨z, (dyeE_equiv e v z).1 hz, e.injective (by simpa only [map_mul] using he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨e z,(dyeE_equiv e v z).2 hz,(map_mul e z z).symm⟩

theorem dyeG_equiv (e : K≃*L) (v t : K) : dyeG (e v) (e t) ↔ dyeG v t := by
  constructor
  · intro h z hz
    exact (commute_map_iff e.injective).1 (h _ ((dyeF_equiv e v z).2 hz))
  · intro h z hz
    obtain ⟨z,rfl⟩ := e.surjective z
    exact (commute_map_iff e.injective).2 (h _ ((dyeF_equiv e v z).1 hz))

end AlgebraicSignature
#print axioms dyeG_equiv

section CentralizingPatches
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance physicalGroupCentralizer : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

theorem physical_commutation_ae {a b : AA} :
    Commute a b ↔ (a.forward∘b.forward:X→X)=ᵐ[μ]b.forward∘a.forward := by
  constructor
  · intro h
    have hab := physical_forward_mul_ae μ a b
    rw [h.eq] at hab
    exact hab.symm.trans (physical_forward_mul_ae μ b a)
  · intro h
    apply physical_forward_ext
    exact (physical_forward_mul_ae μ a b).trans (h.trans (physical_forward_mul_ae μ b a).symm)

def staysOnPair (v s : AA) : Prop := ∀ᵐ x ∂μ,s.forward x=x ∨ s.forward x=v.forward x

theorem commuting_pair_maps_commute {v s t : AA}
    (hs : staysOnPair μ v s) (ht : staysOnPair μ v t) (hsv : Commute s v) (htv : Commute t v) :
    Commute s t := by
  apply (physical_commutation_ae μ).2
  filter_upwards [hs,ht,(physical_commutation_ae μ).1 hsv,(physical_commutation_ae μ).1 htv]
    with x h1 h2 h3 h4
  change s.forward (t.forward x)=t.forward (s.forward x)
  change s.forward (v.forward x)=v.forward (s.forward x) at h3
  change t.forward (v.forward x)=v.forward (t.forward x) at h4
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · simp only [h1,h2]
  · rw [h2,h1,h3,h1,h2]
  · rw [h2,h1,h4,h2]
  · rw [h2,h1,h3,h4,h1,h2]

theorem pair_map_preserved_by_conjugation {v s z : AA}
    (hs : staysOnPair μ v s) (hz : Commute z v) : staysOnPair μ v (z*s*z⁻¹) := by
  have hs' := (inversePreserves μ z).quasiMeasurePreserving.tendsto_ae.eventually hs
  have hz' := ((physical_commutation_ae μ).1 hz).comp_tendsto
    (inversePreserves μ z).quasiMeasurePreserving.tendsto_ae
  filter_upwards [physical_forward_conj_ae μ z s,hs',hz',z.fwd_inv]
    with x h sh zh hx
  change (z*s*z⁻¹).forward x=z.forward (s.forward (z.inverse x)) at h
  change z.forward (v.forward (z.inverse x))=v.forward (z.forward (z.inverse x)) at zh
  change z.forward (z.inverse x)=x at hx
  rw [h]
  rcases sh with sh | sh
  · exact Or.inl ((congrArg (z.forward:X→X) sh).trans hx)
  · exact Or.inr ((congrArg (z.forward:X→X) sh).trans (zh.trans (congrArg (v.forward:X→X) hx)))

theorem pair_map_in_dyeD {H : Subgroup AA} {v s : H} (hInv : s*s=1)
    (hs : staysOnPair μ v.val s.val) (hsv : Commute s v) : dyeD v s := by
  refine ⟨hInv,hsv,fun z hz => ?_⟩
  have hh : Commute z.val v.val := congrArg Subtype.val hz.eq
  have zc : staysOnPair μ v.val (z*s*z⁻¹).val := pair_map_preserved_by_conjugation μ hs hh
  have hzc : Commute (z*s*z⁻¹) v := by
    have e : Commute z⁻¹ v := hz.inv_left
    exact ((hz.mul_left hsv).mul_left e)
  have hzc' : Commute (z*s*z⁻¹).val v.val := congrArg Subtype.val hzc.eq
  exact Subtype.ext (commuting_pair_maps_commute μ zc hs hzc' (congrArg Subtype.val hsv.eq)).eq

/-- The cut provided by the physical construction is both a v-pair
map and commutes with v, so it belongs to the algebraic D_v whenever
retained in the actual full group. -/
theorem cut_is_commuting_pair_map {C : Set X} {v s : AA}
    (h : (s.forward:X→X)=ᵐ[μ](by classical exact C.piecewise v.forward id))
    (hc : (v.forward:X→X)⁻¹' C=ᵐ[μ]C) :
    staysOnPair μ v s ∧ Commute s v := by
  classical
  constructor
  · filter_upwards [h] with x eh
    by_cases hx : x∈C
    · exact Or.inr (eh.trans (Set.piecewise_eq_of_mem _ _ _ hx))
    · exact Or.inl (eh.trans (Set.piecewise_eq_of_notMem _ _ _ hx))
  · apply (physical_commutation_ae μ).2
    have hV := h.comp_tendsto (forwardPreserves μ v).quasiMeasurePreserving.tendsto_ae
    filter_upwards [h,hV,hc] with x e1 e2 eC
    change s.forward (v.forward x)=v.forward (s.forward x)
    change s.forward x=C.piecewise v.forward id x at e1
    change s.forward (v.forward x)=C.piecewise v.forward id (v.forward x) at e2
    have eC' : (v.forward x∈C)=(x∈C) := eC
    rw [e1,e2]
    by_cases hx : x∈C
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,Set.piecewise_eq_of_mem _ _ _ (eC'.symm ▸ hx)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx,Set.piecewise_eq_of_notMem _ _ _ (eC'.symm ▸ hx)]
      rfl

end CentralizingPatches
#print axioms pair_map_in_dyeD
#print axioms cut_is_commuting_pair_map

section QuarterTurns
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
  [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [MeasurableEq X] (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance quarterGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

def manyPhysicalInvolutions (H : Subgroup AA) : Prop :=
  ∀ A : Set X, MeasurableSet A → 0<μ A →
    ∃ u : H, u*u=1 ∧ u≠1 ∧ movedPoints μ u.val ≤ᵐ[μ] A

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] in
private theorem subgroup_forward_ext {H : Subgroup AA} {a b : H}
    (h : (a.val.forward:X→X)=ᵐ[μ]b.val.forward) : a=b :=
  Subtype.ext (physical_forward_ext μ a.val b.val h)

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] in
private theorem subgroup_support_nonzero {H : Subgroup AA} {a : H}
    (h : a≠1) : 0<μ (movedPoints μ a.val) :=
  pos_iff_ne_zero.2 (fun h0 => h (Subtype.ext ((movedPoints_null_iff μ a.val).1 h0)))

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] in
private theorem physical_support_mul_le {a b : AA} {A : Set X}
    (ha : movedPoints μ a ≤ᵐ[μ] A) (hb : movedPoints μ b ≤ᵐ[μ] A) :
    movedPoints μ (a*b) ≤ᵐ[μ] A := by
  filter_upwards [ha,hb,physical_forward_mul_ae μ a b] with x ha hb hh h
  by_contra hx
  have ea : a.forward x=x := not_not.1 (hx ∘ ha)
  have eb : b.forward x=x := not_not.1 (hx ∘ hb)
  change (a*b).forward x=a.forward (b.forward x) at hh
  exact h (hh.trans ((congrArg (a.forward:X→X) eb).trans ea))

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] in
private theorem subgroup_inv_eq_self {H : Subgroup AA} {u : H} (h : u*u=1) : u⁻¹=u :=
  eq_inv_of_mul_eq_one_right h |>.symm

omit [MeasurableEq X] in
set_option maxHeartbeats 1500000 in
/-- An actual supported order-four motion follows from the existence
of arbitrarily local nontrivial involutions: no many-atom counting
or exact equal-measure splitting premise is required. -/
theorem order_four_in_any_positive_event {H : Subgroup AA}
    (many : manyPhysicalInvolutions μ H) {A : Set X} (mA : MeasurableSet A) (pA : 0<μ A) :
    ∃ s : H, (s*s)*(s*s)=1 ∧ s*s≠1 ∧ movedPoints μ s.val ≤ᵐ[μ] A := by
  obtain ⟨u,u2,un,uA⟩ := many _ mA pA
  have up : 0<μ (movedPoints μ u.val) := subgroup_support_nonzero μ un
  have up' : 0<μ (A∩movedPoints μ u.val) := by
    have e : movedPoints μ u.val =ᵐ[μ] A∩movedPoints μ u.val := by
      filter_upwards [uA] with x hx
      apply propext
      exact ⟨fun h => ⟨hx h,h⟩,fun h => h.2⟩
    rw [← measure_congr e]
    exact up
  obtain ⟨C,mC,cA,pC,dc⟩ := positive_separated_submove u.val.forward.measurable mA up'
  obtain ⟨v,v2,vn,vC⟩ := many _ mC pC
  let w := u*v*u⁻¹
  have eui : u⁻¹=u := subgroup_inv_eq_self μ u2
  have eIF : u.val.inverse=u.val.forward := by
    have h := congrArg (fun x : H => x.val.forward) eui
    exact (physical_forward_inv μ u.val).symm.trans h
  have wC : movedPoints μ w.val≤ᵐ[μ](u.val.forward:X→X)⁻¹' C := by
    have vPull := (inversePreserves μ u.val).quasiMeasurePreserving.tendsto_ae.eventually vC
    have wEq := movedPoints_conj μ u.val v.val
    rw [eIF] at wEq vPull
    filter_upwards [wEq,vPull] with x h1 h2 hx
    exact h2 (h1 ▸ hx)
  have vWd : μ ((movedPoints μ w.val)∩(movedPoints μ v.val))=0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [wC,vC] with x hW hV hx
    exact Set.disjoint_left.1 dc (hV hx.2) (hW hx.1)
  have cvw : Commute w v := Subtype.ext (commute_of_ae_disjoint_movedPoints μ _ _ vWd).eq
  have w2 : w*w=1 := by
    calc
      w*w = u*(v*v)*u⁻¹ := by simp [w,mul_assoc]
      _ = 1 := by simp [v2]
  have esq : (u*v)*(u*v)=w*v := by
    rw [show w=u*v*u⁻¹ from rfl,eui]
    exact (mul_assoc (u*v) u v).symm
  have prodNe : w*v≠1 := by
    intro h
    have e : w=v := by calc
      w=w*(v*v) := by rw [v2,mul_one]
      _=(w*v)*v := (mul_assoc _ _ _).symm
      _=v := by rw [h,one_mul]
    rw [e,inter_self] at vWd
    exact vn (Subtype.ext ((movedPoints_null_iff μ v.val).1 vWd))
  have vA : movedPoints μ v.val≤ᵐ[μ]A := vC.trans (Eventually.of_forall cA)
  refine ⟨u*v,?_,esq.symm ▸ prodNe,physical_support_mul_le μ uA vA⟩
  rw [esq]
  calc
    (w*v)*(w*v)=w*((v*w)*v) := by simp only [mul_assoc]
    _=w*((w*v)*v) := by rw [← cvw.eq]
    _=(w*w)*(v*v) := by simp only [mul_assoc]
    _=1 := by simp [w2,v2]

end QuarterTurns
#print axioms order_four_in_any_positive_event

section InnerDye
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
  [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [MeasurableEq X] (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance innerDyeGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem supported_fixed_off {a : AA} {C : Set X} (h : movedPoints μ a ≤ᵐ[μ] C) :
    ∀ᵐ x ∂μ, x∉C → a.forward x=x := by
  filter_upwards [h] with x hx hn
  exact not_not.1 (hn ∘ hx)

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] in
private theorem supported_inverse_fixed_off {a : AA} {C : Set X} (h : movedPoints μ a ≤ᵐ[μ] C) :
    ∀ᵐ x ∂μ, x∉C → a.inverse x=x := by
  have hh : movedPoints μ a⁻¹≤ᵐ[μ]C := by
    filter_upwards [movedPoints_inverse μ a,h] with x e hx hh
    exact hx (e ▸ hh)
  simpa only [physical_forward_inv] using supported_fixed_off μ hh

omit [MeasurableSpace.CountablySeparated X] [MeasurableEq X] [SecondCountableTopology X] in
private theorem inverse_keeps_supporting_set {a : AA} {C : Set X} (h : movedPoints μ a ≤ᵐ[μ] C) :
    ∀ᵐ x ∂μ, x∈C → a.inverse x∈C := by
  have h0 := (inversePreserves μ a).quasiMeasurePreserving.tendsto_ae.eventually (supported_fixed_off μ h)
  filter_upwards [h0,a.fwd_inv] with x ho he hx
  by_contra hn
  have hf := ho hn
  change a.forward (a.inverse x)=x at he
  exact hn ((hf.symm.trans he).symm ▸ hx)

set_option maxHeartbeats 2200000 in
/-- The first genuinely group-theoretic recovery step: no involution
that moves a positive part outside v's support can commute with all
its centralizer conjugates. The witness is a supported order-four
motion assembled from actual local involutions. -/
theorem dyeD_supported {H : Subgroup AA} (many : manyPhysicalInvolutions μ H)
    {v t : H} (hd : dyeD v t) : movedPoints μ t.val≤ᵐ[μ]movedPoints μ v.val := by
  classical
  by_contra h
  have pp : 0<μ ((movedPoints μ v.val)ᶜ ∩ movedPoints μ t.val) := by
    rw [inter_comm,← Set.sdiff_eq]
    exact pos_iff_ne_zero.2 (fun h0 => h (ae_le_set.2 h0))
  obtain ⟨C,mC,cV,pC,d⟩ := positive_separated_submove t.val.forward.measurable
    (measurableSet_movedPoints μ v.val).compl pp
  obtain ⟨z,_,z2,zC⟩ := order_four_in_any_positive_event μ many mC pC
  have hvz : Commute z v := by
    apply Subtype.ext
    apply (commute_of_ae_disjoint_movedPoints μ _ _ ?_).eq
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [zC] with x hx he
    exact cV (hx he.1) he.2
  have eq : (z*t*z⁻¹)*t=t*(z*t*z⁻¹) := (hd.2.2 z hvz).eq
  have e1 := (physical_forward_conj_ae μ z.val t.val).comp_tendsto
    (forwardPreserves μ t.val).quasiMeasurePreserving.tendsto_ae
  have hl := (physical_forward_mul_ae μ (z*t*z⁻¹).val t.val).trans e1
  have hr := (physical_forward_mul_ae μ t.val (z*t*z⁻¹).val).trans
    ((physical_forward_conj_ae μ z.val t.val).mono
      (fun _ hx => congrArg (t.val.forward:X→X) hx))
  have hab : ((z.val.forward:X→X)∘t.val.forward∘z.val.inverse∘t.val.forward)=ᵐ[μ]
      t.val.forward∘z.val.forward∘t.val.forward∘z.val.inverse := by
    have ee : ((z*t*z⁻¹)*t).val.forward=(t*(z*t*z⁻¹)).val.forward :=
      congrArg (fun (w : H) => w.val.forward) eq
    exact hl.symm.trans ((congrArg (fun q : X→ₘ[μ]X => (q:X→X)) ee).eventuallyEq.trans hr)
  have hsq := forward_square_one_ae μ t.val (congrArg Subtype.val hd.1)
  have hsqZ := hsq.comp_tendsto (inversePreserves μ z.val).quasiMeasurePreserving.tendsto_ae
  have hzOff := supported_fixed_off μ zC
  have hzIOff := supported_inverse_fixed_off μ zC
  have eZIT := (forwardPreserves μ t.val).quasiMeasurePreserving.tendsto_ae.eventually hzIOff
  have eZTZ := ((forwardPreserves μ t.val).comp (inversePreserves μ z.val)).quasiMeasurePreserving.tendsto_ae.eventually hzOff
  have zin := inverse_keeps_supporting_set μ zC
  have ez : (z.val.forward:X→X)=ᵐ[μ]z.val.inverse := by
    filter_upwards [hab,hsq,hsqZ,hzOff,hzIOff,eZIT,eZTZ,zin] with x ee sq sqz
      zoff zioff zI zm zIn
    by_cases hx : x∈C
    · have txNot : t.val.forward x∉C := fun hTx => Set.disjoint_left.1 d hx hTx
      have zxIn : z.val.inverse x∈C := zIn hx
      have tzxNot : t.val.forward (z.val.inverse x)∉C :=
        fun hTx => Set.disjoint_left.1 d zxIn hTx
      change (z.val.forward (t.val.forward (z.val.inverse (t.val.forward x)))) =
        t.val.forward (z.val.forward (t.val.forward (z.val.inverse x))) at ee
      change t.val.forward (t.val.forward x)=x at sq
      change t.val.forward (t.val.forward (z.val.inverse x))=z.val.inverse x at sqz
      have mz := zm tzxNot
      change z.val.forward (t.val.forward (z.val.inverse x))=t.val.forward (z.val.inverse x) at mz
      rwa [zI txNot,mz,sq,sqz] at ee
    · exact (zoff hx).trans (zioff hx).symm
  have equalZ : z=z⁻¹ := by
    apply subgroup_forward_ext μ
    simpa only [Subgroup.coe_inv,physical_forward_inv] using ez
  exact z2 ((congrArg (fun q : H => q*z) equalZ).trans (inv_mul_cancel z))

end InnerDye
#print axioms dyeD_supported

section FullSupportRecovery
open MeasurableSpace
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableEq X] (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance fullSupportGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

def admitsInvolutionCuts (H : Subgroup AA) : Prop :=
  ∀ (v : H) (_ : v*v=1) (C : Set X), MeasurableSet C →
    (v.val.forward:X→X)⁻¹' C=ᵐ[μ]C →
    ∃ w : H, w*w=1 ∧ (w.val.forward:X→X)=ᵐ[μ](by classical exact C.piecewise v.val.forward id)

omit [CountablySeparated X] [MeasurableEq X] in
private theorem commute_keeps_inverse_support {a b : AA} (c : Commute a b) :
    (a.inverse:X→X)⁻¹' (movedPoints μ b)=ᵐ[μ]movedPoints μ b := by
  have e : a*b*a⁻¹=b := by rw [c.eq]; simp [mul_assoc]
  have h := movedPoints_conj μ a b
  rw [e] at h
  exact h.symm

omit [CountablySeparated X] [MeasurableEq X] [SecondCountableTopology X] in
private theorem keep_event_forward_of_keep_inverse {a : AA} {C : Set X}
    (h : (a.inverse:X→X)⁻¹' C=ᵐ[μ]C) :
    (a.forward:X→X)⁻¹' C=ᵐ[μ]C := by
  have he := h.comp_tendsto (forwardPreserves μ a).quasiMeasurePreserving.tendsto_ae
  filter_upwards [he,a.inv_fwd] with x h1 hx
  have h1' : (a.inverse (a.forward x)∈C)=(a.forward x∈C) := h1
  change a.inverse (a.forward x)=x at hx
  rw [hx] at h1'
  exact h1'.symm

omit [CountablySeparated X] [MeasurableEq X] in
private theorem original_involution_mem_dyeD {H : Subgroup AA} {v : H} (vi : v*v=1) : dyeD v v := by
  refine ⟨vi,Commute.refl _,fun z h => ?_⟩
  have e : z*v*z⁻¹=v := by rw [h.eq]; simp [mul_assoc]
  rw [e]
  exact Commute.refl _

omit [CountablySeparated X] [MeasurableEq X] in
private theorem dyeE_preserves_cuts {H : Subgroup AA} (cuts : admitsInvolutionCuts μ H)
    {v t : H} (vi : v*v=1) (hE : dyeE v t) {C : Set X}
    (mc : MeasurableSet C) (ivC : (v.val.forward:X→X)⁻¹' C=ᵐ[μ]C)
    (subC : C⊆movedPoints μ v.val) :
    (t.val.forward:X→X)⁻¹' C=ᵐ[μ]C := by
  classical
  obtain ⟨w,wi,hW⟩ := cuts v vi C mc ivC
  have ⟨p,c⟩ := cut_is_commuting_pair_map μ hW ivC
  have wD : dyeD v w := pair_map_in_dyeD μ wi p (Subtype.ext c.eq)
  have cw : Commute t.val w.val := congrArg Subtype.val (hE w wD).eq
  have hW' : movedPoints μ w.val=ᵐ[μ]C := by
    filter_upwards [hW] with x h
    apply propext
    change w.val.forward x≠x ↔ x∈C
    have hh : w.val.forward x=C.piecewise v.val.forward id x := h
    rw [hh]
    by_cases hx : x∈C
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact ⟨fun _ => hx,fun _ => subC hx⟩
    · simp [hx]
  have eqC := commute_keeps_inverse_support μ cw
  have wC := hW'.comp_tendsto (inversePreserves μ t.val).quasiMeasurePreserving.tendsto_ae
  exact keep_event_forward_of_keep_inverse μ (wC.symm.trans (eqC.trans hW'))

set_option maxHeartbeats 3800000 in
/-- When a map commutes with all the admissible cuts of an involution,
it must stay inside each literal two-point v-orbit on v's support.
We use only a countable separating two-coordinate test bank, and
keep the physical maps throughout. -/
theorem dyeE_square_fixes_v_support {H : Subgroup AA} (cuts : admitsInvolutionCuts μ H)
    {v t : H} (vi : v*v=1) (hE : dyeE v t) :
    μ (movedPoints μ (t*t).val ∩ movedPoints μ v.val)=0 := by
  classical
  let F : X→X := v.val.forward
  let T : X→X := t.val.forward
  let S := movedPoints μ v.val
  have mS := measurableSet_movedPoints μ v.val
  have com : Commute t.val v.val := congrArg Subtype.val (hE v (original_involution_mem_dyeD μ vi)).eq
  have kS := keep_event_forward_of_keep_inverse μ (commute_keeps_inverse_support μ com)
  have sq := forward_square_one_ae μ v.val (congrArg Subtype.val vi)
  obtain ⟨e,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let J := ℕ×ℕ×Bool×Bool
  let U (j : J) : Set X := {x | e x j.1=j.2.2.1 ∧ e x j.2.1=j.2.2.2}
  have mU (j : J) : MeasurableSet (U j) := (measurableSet_eq_fun
    ((measurable_pi_apply _).comp me) measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp me) measurable_const)
  let C (j : J) := S∩(U j ∪ F⁻¹' U j)
  have sc (j : J) : C j⊆S := inter_subset_left
  have mC (j : J) : MeasurableSet (C j) := mS.inter ((mU j).union (v.val.forward.measurable (mU j)))
  have vC (j : J) : F⁻¹' C j=ᵐ[μ]C j := by
    filter_upwards [sq,forward_preimage_movedPoints μ v.val] with x h1 h2
    have h1' : F (F x)=x := h1
    have h2' : (F x∈S)=(x∈S) := h2
    apply propext
    change (F x∈S ∧ (F x∈U j ∨ F (F x)∈U j)) ↔ (x∈S ∧ (x∈U j ∨ F x∈U j))
    rw [h1',h2']
    tauto
  have ca (j : J) : T⁻¹' C j=ᵐ[μ]C j := dyeE_preserves_cuts μ cuts vi hE (mC j) (vC j) (sc j)
  have pair : ∀ᵐ x ∂μ, x∈S → T x=x ∨ T x=F x := by
    filter_upwards [ae_all_iff.2 ca,kS] with x fix k hx
    by_contra! h
    have i0 : ∃ i,e (T x) i ≠ e x i := by
      by_contra! h0
      exact h.1 (ie (funext h0))
    have i1 : ∃ i,e (T x) i ≠ e (F x) i := by
      by_contra! h0
      exact h.2 (ie (funext h0))
    obtain ⟨i,hi⟩ := i0
    obtain ⟨l,hl⟩ := i1
    let j : J := (i,l,e (T x) i,e (T x) l)
    have km : (T x∈S)=(x∈S) := k
    have hit : T x∈C j := ⟨km.symm ▸ hx,Or.inl ⟨rfl,rfl⟩⟩
    have hm : (T x∈C j)=(x∈C j) := fix j
    rcases (hm ▸ hit).2 with h | h
    · exact hi h.1.symm
    · exact hl h.2.symm
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [pair,sq,physical_forward_mul_ae μ t.val t.val,
    (physical_commutation_ae μ).1 com] with x h hS hM hC hn
  have ne : (t*t).val.forward x≠x := hn.1
  have hM' : (t*t).val.forward x=T (T x) := hM
  change F (F x)=x at hS
  change T (F x)=F (T x) at hC
  rcases h hn.2 with ht | ht
  · exact ne (hM'.trans ((congrArg T ht).trans ht))
  · exact ne (hM'.trans ((congrArg T ht).trans (hC.trans ((congrArg F ht).trans hS))))

end FullSupportRecovery
#print axioms dyeE_square_fixes_v_support

section Recognition
open MeasurableSpace
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableEq X] (μ : Measure X)
local notation "AA" => PhysicalAEAuto μ μ
local instance recognitionGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

omit [CountablySeparated X] [MeasurableEq X] in
private theorem noncommute_of_separated_positive_motion {H : Subgroup AA}
    {t w : H} {C : Set X} (wn : w≠1) (wC : movedPoints μ w.val≤ᵐ[μ]C)
    (d : Disjoint C ((t.val.forward:X→X)⁻¹' C)) :
    ¬Commute t w := by
  intro hw
  have hw' : Commute t.val w.val := congrArg Subtype.val hw.eq
  have hTw := (forwardPreserves μ t.val).quasiMeasurePreserving.tendsto_ae.eventually
    (supported_fixed_off μ wC)
  have hi := t.val.inv_fwd.comp_tendsto (forwardPreserves μ w.val).quasiMeasurePreserving.tendsto_ae
  apply wn
  apply subgroup_forward_ext μ
  apply EventuallyEq.trans _ (physical_forward_one_ae μ).symm
  filter_upwards [wC,hTw,hi,t.val.inv_fwd,(physical_commutation_ae μ).1 hw'] with x hWC hTW h1 h2 htw
  by_contra n
  have ct : x∈C := hWC n
  have rT : t.val.forward x∉C := fun hC => Set.disjoint_left.1 d ct hC
  change t.val.inverse (t.val.forward (w.val.forward x))=w.val.forward x at h1
  change t.val.inverse (t.val.forward x)=x at h2
  change t.val.forward (w.val.forward x)=w.val.forward (t.val.forward x) at htw
  have he := htw.trans (hTW rT)
  exact n (h1.symm.trans ((congrArg (t.val.inverse:X→X) he).trans h2))

private theorem disjoint_v_support_in_dyeE {H : Subgroup AA}
    (many : manyPhysicalInvolutions μ H) {v z : H}
    (h : μ (movedPoints μ z.val ∩ movedPoints μ v.val)=0) : dyeE v z := by
  intro t hd
  have hh := dyeD_supported μ many hd
  apply Subtype.ext
  apply (commute_of_ae_disjoint_movedPoints μ _ _ ?_).eq
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hh,measure_eq_zero_iff_ae_notMem.1 h] with x hT avoid hx
  exact avoid ⟨hx.1,hT hx.2⟩

/-- The physical support relation is recognized by a formula in the
language of the abstract group. The right-hand marker must be an
involution. All left-hand witnesses are arbitrary automorphisms. -/
theorem physical_support_recognition {H : Subgroup AA}
    (many : manyPhysicalInvolutions μ H) (cuts : admitsInvolutionCuts μ H)
    {v t : H} (vi : v*v=1) :
    dyeG v t ↔ movedPoints μ t.val≤ᵐ[μ]movedPoints μ v.val := by
  constructor
  · intro gt
    by_contra! n
    have pT : 0<μ ((movedPoints μ v.val)ᶜ∩movedPoints μ t.val) := by
      rw [inter_comm,← Set.sdiff_eq]
      exact pos_iff_ne_zero.2 (fun e => n (ae_le_set.2 e))
    obtain ⟨C,mC,cS,pC,d⟩ := positive_separated_submove t.val.forward.measurable
      (measurableSet_movedPoints μ v.val).compl pT
    obtain ⟨z,_,z2,hz⟩ := order_four_in_any_positive_event μ many mC pC
    have zV : μ (movedPoints μ z.val ∩ movedPoints μ v.val)=0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hz] with x hx hX
      exact cS (hx hX.1) hX.2
    have zE := disjoint_v_support_in_dyeE μ many zV
    have wF : dyeF v (z*z) := ⟨z,zE,rfl⟩
    have wC : movedPoints μ (z*z).val≤ᵐ[μ]C := physical_support_mul_le μ hz hz
    exact noncommute_of_separated_positive_motion μ z2 wC d ((gt _) wF)
  · intro h z hz
    obtain ⟨r,hr,rfl⟩ := hz
    have sz := dyeE_square_fixes_v_support μ cuts vi hr
    apply Subtype.ext
    apply (commute_of_ae_disjoint_movedPoints μ _ _ ?_).eq
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [h,measure_eq_zero_iff_ae_notMem.1 sz] with x hx hd ht
    exact hd ⟨ht.2,hx ht.1⟩

end Recognition
#print axioms physical_support_recognition

end
end InvariantsUniversality.Transport.Reconstruct

public section
open Set Function
namespace InvariantsUniversality.Transport.Reconstruct
noncomputable section
variable {A B I J : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

/-- An order-dense selected label family determines a complete Boolean
algebra. Density is from below inside every nonzero event; the selected
supports need not themselves be closed under union or complement. -/
theorem events_ext_of_order_dense (a : I→A)
    (ad : ∀ u≠⊥,∃ i,a i≠⊥∧a i≤u) {u v : A}
    (h : ∀ i,a i≤u↔a i≤v) : u=v := by
  have sub {p q : A} (h : ∀ i,a i≤p→a i≤q) : p≤q := by
    by_contra! h0
    have dn : p⊓qᶜ ≠ ⊥ := by
      intro e
      exact h0 (disjoint_compl_right_iff.1 (disjoint_iff.2 e))
    obtain ⟨i,ni,il⟩ := ad _ dn
    have ib : a i≤q := h i (il.trans inf_le_left)
    exact ni (le_bot_iff.mp ((le_inf ib (il.trans inf_le_right)).trans (inf_compl_eq_bot).le))
  exact le_antisymm (sub (fun i => (h i).mp)) (sub (fun i => (h i).mpr))

private theorem labeled_disjoint_preserved (a : I→A) (b : J→B) (E : I≃J)
    (ad : ∀ u≠⊥,∃ i,a i≠⊥∧a i≤u) (bd : ∀ u≠⊥,∃ j,b j≠⊥∧b j≤u)
    (z : ∀ i,b (E i)=⊥↔a i=⊥)
    (r : ∀ i j,a i≤a j↔b (E i)≤b (E j))
    (i j : I) : Disjoint (a i) (a j) ↔ Disjoint (b (E i)) (b (E j)) := by
  constructor
  · intro h
    apply disjoint_iff.2
    by_contra! d
    obtain ⟨k,nk,kl⟩ := bd _ d
    obtain ⟨l,rfl⟩ := E.surjective k
    have hh := le_inf ((r l i).2 (kl.trans inf_le_left)) ((r l j).2 (kl.trans inf_le_right))
    exact nk ((z l).2 (le_bot_iff.mp (hh.trans (disjoint_iff.1 h).le)))
  · intro h
    apply disjoint_iff.2
    by_contra! d
    obtain ⟨k,nk,kl⟩ := ad _ d
    have hh := le_inf ((r k i).1 (kl.trans inf_le_left)) ((r k j).1 (kl.trans inf_le_right))
    exact nk ((z k).1 (le_bot_iff.mp (hh.trans (disjoint_iff.1 h).le)))

private def liftLabelOrder (a : I→A) (b : J→B) (E : I≃J) (u : A) : B :=
  sSup {w | ∃ i,a i≤u ∧ w=b (E i)}

private theorem liftLabelOrder_mono (a : I→A) (b : J→B) (E : I≃J) : Monotone (liftLabelOrder a b E) :=
  fun _ _ hu => sSup_le_sSup (by rintro _ ⟨i,hi,rfl⟩; exact ⟨i,hi.trans hu,rfl⟩)

private theorem liftLabelOrder_le_iff (a : I→A) (b : J→B) (E : I≃J)
    (ad : ∀ u≠⊥,∃ i,a i≠⊥∧a i≤u)
    (z : ∀ i,b (E i)=⊥↔a i=⊥)
    (r : ∀ i j,a i≤a j↔b (E i)≤b (E j))
    (d : ∀ i j,Disjoint (a i) (a j)↔Disjoint (b (E i)) (b (E j)))
    (u : A) (i : I) :
    b (E i)≤liftLabelOrder a b E u ↔ a i≤u := by
  constructor
  · intro hi
    by_contra! ni
    have happ : a i⊓uᶜ≠⊥ :=
      fun e => ni (disjoint_compl_right_iff.1 (disjoint_iff.2 e))
    obtain ⟨j,nj,hj⟩ := ad _ happ
    have hd : Disjoint (b (E j)) (liftLabelOrder a b E u) := by
      apply disjoint_sSup_iff.2
      rintro _ ⟨k,hk,rfl⟩
      exact (d j k).1 ((disjoint_compl_left.mono (hj.trans inf_le_right) hk))
    have hj' : b (E j) ≤ liftLabelOrder a b E u :=
      ((r j i).1 (hj.trans inf_le_left)).trans hi
    exact nj ((z j).1 (disjoint_self.1 (hd.mono_right hj')))
  · intro hi
    exact le_sSup ⟨i,hi,rfl⟩

/-- The order isomorphism on the dense nonzero-support tests extends
uniquely to all physical events, without needing a surjective family
of supports. This is the order-theoretic part of Dye reconstruction. -/
theorem extend_dense_label_orderIso (a : I→A) (b : J→B) (E : I≃J)
    (ad : ∀ u≠⊥,∃ i,a i≠⊥∧a i≤u) (bd : ∀ u≠⊥,∃ j,b j≠⊥∧b j≤u)
    (z : ∀ i,b (E i)=⊥↔a i=⊥)
    (r : ∀ i j,a i≤a j↔b (E i)≤b (E j)) :
    ∃! T : A≃o B, ∀ i,T (a i)=b (E i) := by
  let d := labeled_disjoint_preserved a b E ad bd z r
  let s := liftLabelOrder a b E
  let t := liftLabelOrder b a E.symm
  have hs u i : b (E i)≤s u ↔ a i≤u := liftLabelOrder_le_iff a b E ad z r d u i
  have ht u j : a (E.symm j)≤t u ↔ b j≤u := by
    apply liftLabelOrder_le_iff b a E.symm bd
    · intro j
      simpa using (z (E.symm j)).symm
    · intro j k
      simpa using (r (E.symm j) (E.symm k)).symm
    · intro j k
      simpa using (d (E.symm j) (E.symm k)).symm
  have ts (u : A) : t (s u)=u := by
    apply events_ext_of_order_dense a ad
    intro i
    have ht' : a i≤t (s u) ↔ b (E i)≤s u := by simpa using ht (s u) (E i)
    exact ht'.trans (hs u i)
  have st (u : B) : s (t u)=u := by
    apply events_ext_of_order_dense b bd
    intro j
    have hs' : b j≤s (t u) ↔ a (E.symm j)≤t u := by simpa using hs (t u) (E.symm j)
    exact hs'.trans (ht u j)
  let F : A≃o B :=
    { toFun := s, invFun := t, left_inv := ts, right_inv := st
      map_rel_iff' := fun {u v} =>
        ⟨fun h => (ts u) ▸ (ts v) ▸ liftLabelOrder_mono b a E.symm h,
          fun h => liftLabelOrder_mono a b E h⟩ }
  have hF (i : I) : F (a i)=b (E i) := by
    apply events_ext_of_order_dense b bd
    intro j
    obtain ⟨k,rfl⟩ := E.surjective j
    exact (hs _ k).trans (r k i)
  refine ⟨F,hF,?_⟩
  intro H hH
  apply OrderIso.ext
  funext u
  apply events_ext_of_order_dense b bd
  intro j
  obtain ⟨k,rfl⟩ := E.surjective j
  change b (E k)≤H u ↔ b (E k)≤s u
  have hK : b (E k)≤H u ↔ a k≤u := by rw [← hH k]; exact H.le_iff_le
  exact hK.trans (hs u k).symm

#print axioms extend_dense_label_orderIso
end
end InvariantsUniversality.Transport.Reconstruct


public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
section RecoveredEventIso
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableEq X] (μ : Measure X) [IsFiniteMeasure μ]
variable {Y : Type*} [MeasurableSpace Y] [CountablySeparated Y] [TopologicalSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [MeasurableEq Y] (ν : Measure Y) [IsFiniteMeasure ν]

local instance physicalGroupSource : Group (PhysicalAEAuto μ μ) :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
local instance physicalGroupTarget : Group (PhysicalAEAuto ν ν) :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

def physicalEventSupport (a : PhysicalAEAuto μ μ) : EventMeasureAlgebra μ :=
  EventMeasureAlgebra.ofSet μ (measurableSet_movedPoints μ a)

omit [CountablySeparated X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem event_support_le_iff {a b : PhysicalAEAuto μ μ} :
    physicalEventSupport μ a≤physicalEventSupport μ b ↔
      movedPoints μ a≤ᵐ[μ]movedPoints μ b :=
  restrict_le_iff_event_aeLE _ (measurableSet_movedPoints μ a) (measurableSet_movedPoints μ b)

omit [CountablySeparated X] in
theorem event_support_bot_iff {a : PhysicalAEAuto μ μ} :
    physicalEventSupport μ a=⊥ ↔ a=1 :=
  (eventMeasureAlgebra_ofSet_eq_bot_iff (measurableSet_movedPoints μ a)).trans
    (movedPoints_null_iff μ a)

omit [CountablySeparated X] in
theorem density_of_event_supports {H : Subgroup (PhysicalAEAuto μ μ)}
    (h : manyPhysicalInvolutions μ H) :
    ∀ u : EventMeasureAlgebra μ, u≠⊥ →
      ∃ i : {v : H // v*v=1}, physicalEventSupport μ i.val.val≠⊥ ∧
        physicalEventSupport μ i.val.val≤u := by
  intro u u0
  have bP : 0<μ u.rep := pos_iff_ne_zero.2
    (fun h => u0 ((eventMeasureAlgebra_rep_zero_iff u).1 h))
  obtain ⟨v,d,n,hv⟩ := h u.rep u.rep_measurable bP
  refine ⟨⟨v,d⟩,fun h0 => n (Subtype.ext ((event_support_bot_iff μ).1 h0)),?_⟩
  change μ.restrict (movedPoints μ v.val)≤u.val
  rw [u.rep_restrict]
  exact (restrict_le_iff_event_aeLE μ (measurableSet_movedPoints μ v.val) u.rep_measurable).2 hv

/-- The complete Boolean event order recovered by an abstract group
isomorphism agrees on each physical involution support. -/
theorem reconstruct_event_order_of_abstract_iso
    {H : Subgroup (PhysicalAEAuto μ μ)} {K : Subgroup (PhysicalAEAuto ν ν)}
    (manyH : manyPhysicalInvolutions μ H) (cutH : admitsInvolutionCuts μ H)
    (manyK : manyPhysicalInvolutions ν K) (cutK : admitsInvolutionCuts ν K)
    (e : H≃*K) :
    ∃! T : EventMeasureAlgebra μ≃o EventMeasureAlgebra ν, ∀ v : H, v*v=1 →
      T (physicalEventSupport μ v.val)=physicalEventSupport ν (e v).val := by
  let I := {v : H // v*v=1}
  let J := {v : K // v*v=1}
  let a (v : I) := physicalEventSupport μ v.val.val
  let b (v : J) := physicalEventSupport ν v.val.val
  let F : I≃J :=
    { toFun := fun v => ⟨e v.val,by rw [← map_mul,v.property,map_one]⟩
      invFun := fun v => ⟨e.symm v.val,by rw [← map_mul,v.property,map_one]⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
  have z (v : I) : b (F v)=⊥↔a v=⊥ := by
    change physicalEventSupport ν (e v.val).val=⊥↔physicalEventSupport μ v.val.val=⊥
    rw [event_support_bot_iff,event_support_bot_iff]
    constructor
    · intro h
      have hv : e v.val=1 := Subtype.ext h
      exact congrArg Subtype.val (e.injective (hv.trans (map_one e).symm))
    · intro h
      have hv : v.val=1 := Subtype.ext h
      exact congrArg Subtype.val (hv ▸ map_one e)
  have r (u v : I) : a u≤a v↔b (F u)≤b (F v) := by
    change physicalEventSupport μ u.val.val≤physicalEventSupport μ v.val.val↔
      physicalEventSupport ν (e u.val).val≤physicalEventSupport ν (e v.val).val
    have eh : e v.val * e v.val=1 := by rw [← map_mul,v.property,map_one]
    rw [event_support_le_iff,event_support_le_iff]
    exact (physical_support_recognition μ manyH cutH v.property).symm.trans
      ((dyeG_equiv e v.val u.val).symm.trans (physical_support_recognition ν manyK cutK eh))
  obtain ⟨T,hT,uT⟩ := extend_dense_label_orderIso a b F
    (density_of_event_supports μ manyH) (density_of_event_supports ν manyK) z r
  exact ⟨T,fun v h => hT ⟨v,h⟩,fun S hS => uT S (fun i=>hS i.val i.property)⟩

end RecoveredEventIso
#print axioms reconstruct_event_order_of_abstract_iso
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function Set Filter MeasureTheory Topology
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
section Saturation
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] (μ : Measure X)
  [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
  (mg : ∀ g : G, Measurable (fun x : X => g • x))

include mg in
set_option maxHeartbeats 1000000 in
/-- Countably many translates recover the essential saturation of an
actual Borel event; no countability of the group or choice of orbit representatives
is assumed. -/
theorem exists_essential_translation_saturation {A : Set X} (mA : MeasurableSet A) :
    ∃ S : Set X, MeasurableSet S ∧ A⊆S ∧ (∀ g : G, g • S =ᵐ[μ] S) ∧
      ∀ B : Set X, (∀ g : G, μ ((g • A)∩B)=0) → μ (S∩B)=0 := by
  classical
  let V (J : Finset G) : Set X := ⋃ g∈J, g • A
  have hV (J : Finset G) : MeasurableSet (V J) := by
    refine MeasurableSet.biUnion J.countable_toSet fun g _ => ?_
    rw [← preimage_smul_inv]
    exact (mg g⁻¹) mA
  have monoV : Monotone V := by
    intro J L h x hx
    obtain ⟨g,hg,hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨g,h hg,hx⟩
  let vals := range (fun J => μ (V J))
  obtain ⟨s,_,st,hs⟩ := exists_seq_tendsto_sSup (range_nonempty (fun J => μ (V J))) (OrderTop.bddAbove vals)
  choose J hJ using hs
  let K : ℕ→Finset G := fun n => insert 1 ((Finset.range (n+1)).biUnion J)
  have km : Monotone K := by
    intro n k h
    exact Finset.insert_subset_insert _ (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ h)))
  have subJK (n : ℕ) : J n⊆K n := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨n,Finset.mem_range.2 (Nat.lt_succ_self _),hx⟩)
  let S : Set X := ⋃ n, V (K n)
  have mS : MeasurableSet S := MeasurableSet.iUnion fun n => hV (K n)
  have sA : A⊆S := by
    apply subset_iUnion_of_subset 0
    exact fun x hx => mem_iUnion₂.2 ⟨1,Finset.mem_insert_self _ _,by simpa using hx⟩
  have closeS : μ S=sSup vals := by
    change μ (⋃ n, V (K n))=sSup vals
    rw [show μ (⋃ n, V (K n)) = ⨆ n, μ (V (K n)) from (monoV.comp km).measure_iUnion]
    apply le_antisymm
    · exact iSup_le fun n => le_sSup ⟨K n,rfl⟩
    · apply le_of_tendsto' st
      intro n
      rw [← hJ n]
      exact (measure_mono (monoV (subJK n))).trans (le_iSup (fun j => μ (V (K j))) n)
  have vTrans (g : G) (J : Finset G) : g • V J=V (J.image (g*·)) := by
    simp only [V,smul_set_iUnion,smul_smul]
    ext x
    simp only [mem_iUnion,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨g*i,⟨i,hi,rfl⟩,hx⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,hx⟩
  have vUnion (J L : Finset G) : V (J∪L)=V J∪V L := by
    ext x
    simp only [V,Finset.mem_union,mem_iUnion,mem_union]
    aesop
  have eUnion (g : G) : S∪g • S = ⋃ n, V (K n ∪ (K n).image (g*·)) := by
    rw [show S=⋃n,V (K n) from rfl,smul_set_iUnion]
    simp only [vUnion,← vTrans,iUnion_union_distrib]
  have hMono (g : G) : Monotone (fun n => V (K n ∪ (K n).image (g*·))) :=
    fun _ _ h => monoV (Finset.union_subset_union (km h) (Finset.image_subset_image (km h)))
  have ub (g : G) : μ (S∪ g • S)≤μ S := by
    rw [eUnion,closeS,(hMono g).measure_iUnion]
    exact iSup_le fun n => le_sSup ⟨_,rfl⟩
  have sized (g : G) : g • S =ᵐ[μ] S := by
    have XX : MeasurableSet (g • S) := by rw [← preimage_smul_inv]; exact (mg g⁻¹) mS
    have a1 := ae_eq_of_subset_of_measure_ge (μ:=μ) (subset_union_left : S⊆S∪g • S)
      (ub g) mS.nullMeasurableSet (measure_ne_top μ _)
    have a2 := ae_eq_of_subset_of_measure_ge (μ:=μ) (subset_union_right : g • S⊆S∪g • S)
      (by rw [measure_smul]; exact ub g) XX.nullMeasurableSet (measure_ne_top μ _)
    exact a2.trans a1.symm
  refine ⟨S,mS,sA,sized,?_⟩
  intro B hB
  simp only [S,V,iUnion_inter]
  exact measure_iUnion_null_iff.2 fun n => (measure_biUnion_null_iff (K n).countable_toSet).2 fun g _ => hB g

include mg in
/-- Both nonnull events have some translate with positive overlap:
the only topological input needed for the later disjoint sewing is
measurability of the original group translations. -/
theorem positive_translate_of_ergodic
    (erg : ∀ S : Set X, MeasurableSet S → (∀ g : G,g • S =ᵐ[μ] S) →
      (μ S=0 ∨ μ Sᶜ=0))
    {A B : Set X} (mA : MeasurableSet A) (aP : 0<μ A) (bP : 0<μ B) :
    ∃ g : G, 0 < μ ((g • A)∩B) := by
  obtain ⟨S,mS,sA,sInv,sCover⟩ := exists_essential_translation_saturation μ mg mA
  have sP : 0<μ S := aP.trans_le (measure_mono sA)
  have sC : μ Sᶜ=0 := (erg S mS sInv).resolve_left sP.ne'
  by_contra! h
  have hZ := sCover B fun g => le_bot_iff.mp (h g)
  have e : B = (S∩B)∪(Sᶜ∩B) := by rw [← union_inter_distrib_right,union_compl_self,univ_inter]
  have hh : μ B≤0 := calc
    μ B = μ ((S∩B)∪(Sᶜ∩B)) := congrArg (μ : Set X→ℝ≥0∞) e
    _ ≤ μ (S∩B)+μ (Sᶜ∩B) := measure_union_le _ _
    _ = 0 := by rw [hZ,measure_mono_null inter_subset_left sC,zero_add]
  exact bP.not_ge hh

end Saturation
#print axioms exists_essential_translation_saturation
#print axioms positive_translate_of_ergodic

section Swaps
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  (μ : Measure X) [SMulInvariantMeasure G X μ]
  (mg : ∀ g : G, Measurable (fun x : X=>g • x))

include mg in
/-- Actual Borel orbit involution that exchanges one piece and its
specified translate and is the identity elsewhere. -/
theorem actual_translate_involution (g : G) {C : Set X} (mC : MeasurableSet C)
    (d : Disjoint C (g • C)) :
    ∃ s : X→X, MeasurePreserving s μ μ ∧ Involutive s ∧
      (∀ x∈C, s x=g • x) ∧ (∀ x∈g • C, s x=g⁻¹ • x) ∧
      (∀ x∉ C∪g • C, s x=x) ∧ (∀ x,∃ h : G,s x=h • x) := by
  classical
  let D := g • C
  have mD : MeasurableSet D := by
    change MeasurableSet (g • C)
    rw [← preimage_smul_inv]
    exact (mg g⁻¹) mC
  let s : X→X := C.piecewise (g • ·) (D.piecewise (g⁻¹ • ·) id)
  have gCD {x : X} (h : x∈C) : g • x∈D := ⟨x,h,rfl⟩
  have gDC {x : X} (h : x∈D) : g⁻¹ • x∈C := by
    obtain ⟨y,hy,e⟩ := h
    rw [← e,inv_smul_smul]
    exact hy
  have eC (x : X) (h : x∈C) : s x=g • x := by simp [s,h]
  have eD (x : X) (h : x∈D) : s x=g⁻¹ • x := by
    have nC : x∉C := fun hC => Set.disjoint_left.1 d hC h
    simp [s,nC,h]
  have eOut (x : X) (h : x∉C∪D) : s x=x := by
    have nC : x∉C := fun hC => h (Or.inl hC)
    have nD : x∉D := fun hD => h (Or.inr hD)
    simp [s,nC,nD]
  have aInv : Involutive s := by
    intro x
    by_cases hC : x∈C
    · rw [eC x hC,eD _ (gCD hC),inv_smul_smul]
    · by_cases hD : x∈D
      · rw [eD x hD,eC _ (gDC hD),smul_inv_smul]
      · have h := eOut x (fun h => h.elim hC hD)
        rw [h,h]
  have ms : Measurable s := (mg g).piecewise mC ((mg g⁻¹).piecewise mD measurable_id)
  refine ⟨s,⟨ms,?_⟩,aInv,eC,eD,eOut,?_⟩
  · ext B mB
    rw [Measure.map_apply ms mB]
    let A := (g • ·) ⁻¹' (B∩D)
    let A' := (g⁻¹ • ·) ⁻¹' (B∩C)
    let R := B\(C∪D)
    have mA : MeasurableSet A := (mg g) (mB.inter mD)
    have mA' : MeasurableSet A' := (mg g⁻¹) (mB.inter mC)
    have mR : MeasurableSet R := mB.diff (mC.union mD)
    have aC : A⊆C := by
      intro x h
      simpa only [inv_smul_smul] using gDC h.2
    have aD : A'⊆D := by
      intro x h
      simpa only [smul_inv_smul] using gCD h.2
    have d2 : Disjoint A A' := d.mono aC aD
    have d3 : Disjoint (A∪A') R := Set.disjoint_left.2 fun _ h hR =>
      hR.2 (h.elim (fun h => Or.inl (aC h)) (fun h => Or.inr (aD h)))
    have pr : s⁻¹' B=(A∪A')∪R := by
      ext x
      by_cases hC : x∈C
      · have nD : x∉D := fun hD => Set.disjoint_left.1 d hC hD
        simp only [mem_preimage,eC x hC,mem_union]
        exact ⟨fun hx => Or.inl (Or.inl ⟨hx,gCD hC⟩),
          fun h => h.elim (fun h => h.elim (fun hh => hh.1) (fun hh => (nD (aD hh)).elim))
            (fun hh => (hh.2 (Or.inl hC)).elim)⟩
      · by_cases hD : x∈D
        · simp only [mem_preimage,eD x hD,mem_union]
          exact ⟨fun hx => Or.inl (Or.inr ⟨hx,gDC hD⟩),
            fun h => h.elim (fun h => h.elim (fun hh => (hC (aC hh)).elim) (fun hh => hh.1))
              (fun hh => (hh.2 (Or.inr hD)).elim)⟩
        · have h : x∉C∪D := fun h => h.elim hC hD
          simp only [mem_preimage,eOut x h,mem_union]
          exact ⟨fun hx => Or.inr ⟨hx,h⟩,
            fun hx => hx.elim (fun hh => hh.elim (fun hh => (hC (aC hh)).elim)
              (fun hh => (hD (aD hh)).elim)) (fun hh => hh.1)⟩
    rw [pr,measure_union d3 mR,measure_union d2 mA']
    dsimp only [A,A',R]
    rw [measure_preimage_smul,measure_preimage_smul,add_comm (μ (B∩D)),
      ← measure_union (d.mono inter_subset_right inter_subset_right) (mB.inter mD),
      ← inter_union_distrib_left,measure_inter_add_sdiff _ (mC.union mD)]
  · intro x
    by_cases hC : x∈C
    · exact ⟨g,eC _ hC⟩
    · by_cases hD : x∈D
      · exact ⟨g⁻¹,eD _ hD⟩
      · exact ⟨1,(eOut _ (fun h=>h.elim hC hD)).trans (one_smul _ _).symm⟩

end Swaps
#print axioms actual_translate_involution


section DiffuseEvents
open MeasurableSpace
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X] {μ : Measure X} (noAtoms : ∀ x : X, μ {x}=0)

include noAtoms in
/-- On the original countably separated Borel space, each positive
event has two disjoint positive Borel subevents. -/
theorem disjoint_nonnull_subsets {A : Set X} (mA : MeasurableSet A) (pA : 0<μ A) :
    ∃ B C : Set X, MeasurableSet B ∧ MeasurableSet C ∧ B⊆A ∧ C⊆A ∧
      Disjoint B C ∧ 0<μ B ∧ 0<μ C := by
  classical
  obtain ⟨f,mf,ifn⟩ := measurable_injection_nat_bool_of_countablySeparated (α:=X)
  let B (n : ℕ) (b : Bool) := A ∩ {x | f x n=b}
  have mB (n : ℕ) (b : Bool) : MeasurableSet (B n b) :=
    mA.inter (measurableSet_eq_fun ((measurable_pi_apply n).comp mf) measurable_const)
  have apart (n : ℕ) : Disjoint (B n true) (B n false) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have he : true=false := hx.2.symm.trans hy.2
    cases he
  by_cases h : ∃ n, 0<μ (B n true) ∧ 0<μ (B n false)
  · obtain ⟨n,h1,h2⟩ := h
    exact ⟨B n true,B n false,mB _ _,mB _ _,inter_subset_left,inter_subset_left,apart n,h1,h2⟩
  · have picked (n : ℕ) : ∃ b : Bool, μ (A\B n b)=0 := by
      have hn := not_exists.mp h n
      by_cases h1 : 0<μ (B n true)
      · refine ⟨true,?_⟩
        have eq : A\B n true=B n false := by
          ext x
          change (x∈A ∧ ¬(x∈A ∧ f x n=true)) ↔ (x∈A ∧ f x n=false)
          cases hf : f x n <;> simp
        rw [eq]
        exact le_bot_iff.mp (le_of_not_gt (fun h2 => hn ⟨h1,h2⟩))
      · refine ⟨false,?_⟩
        have eq : A\B n false=B n true := by
          ext x
          change (x∈A ∧ ¬(x∈A ∧ f x n=false)) ↔ (x∈A ∧ f x n=true)
          cases hf : f x n <;> simp
        rw [eq]
        exact le_bot_iff.mp (le_of_not_gt h1)
    choose b hb using picked
    let E := ⋂ n,B n (b n)
    have none : μ (A\E)=0 := by
      have ee : A\E=⋃ n,A\B n (b n) := by
        rw [Set.sdiff_eq,compl_iInter,inter_iUnion]
        rfl
      rw [ee,measure_iUnion_null_iff]
      exact hb
    have eSub : E⊆A := (iInter_subset _ 0).trans inter_subset_left
    have mass : μ E=0 := by
      by_cases hE : E.Nonempty
      · obtain ⟨x,hx⟩ := hE
        have ee : E⊆{x} := by
          intro y hy
          apply mem_singleton_iff.2
          apply ifn
          funext n
          exact (mem_iInter.1 hy n).2.trans (mem_iInter.1 hx n).2.symm
        exact measure_mono_null ee (noAtoms x)
      · rw [not_nonempty_iff_eq_empty.1 hE,measure_empty]
    have hh := measure_sdiff_add_inter (μ:=μ) A (MeasurableSet.iInter (fun n => mB n (b n)))
    rw [none,inter_eq_right.2 eSub,mass,add_zero] at hh
    exact (pA.ne' hh.symm).elim

end DiffuseEvents
#print axioms disjoint_nonnull_subsets

section LocalRichness
open MeasurableSpace
variable {G X : Type*} [Group G] [MeasurableSpace X] [CountablySeparated X] [MulAction G X]
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
  (noAtoms : ∀ x : X, μ {x}=0)
  (mg : ∀ g : G, Measurable (fun x : X=>g • x))

include mg noAtoms in
/-- Physical involutions in an ergodic diffuse action have a nonnull
support within every positive Borel event, even for nondiscrete G. -/
theorem positive_event_has_orbit_involution
    (erg : ∀ S : Set X, MeasurableSet S → (∀ g : G,g • S=ᵐ[μ]S) → (μ S=0 ∨ μ Sᶜ=0))
    {A : Set X} (mA : MeasurableSet A) (pA : 0<μ A) :
    ∃ s : X→X, MeasurePreserving s μ μ ∧ Involutive s ∧
      (∀ x∉A,s x=x) ∧ (∀ x,∃ g : G,s x=g • x) ∧ 0<μ {x | s x≠x} := by
  obtain ⟨B,C,mB,mC,bA,cA,disj,pB,pC⟩ := disjoint_nonnull_subsets noAtoms mA pA
  obtain ⟨g,h⟩ := positive_translate_of_ergodic μ mg erg mB pB pC
  let D := B∩(g • ·)⁻¹' C
  have mD : MeasurableSet D := mB.inter ((mg g) mC)
  have smD : g • D ⊆ C := by
    rintro x ⟨y,hy,rfl⟩
    exact hy.2
  have dd : Disjoint D (g • D) := disj.mono inter_subset_left smD
  have hD : 0<μ D := by
    have e : g • D=(g • B)∩C := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩
      · intro hx
        rcases hx.1 with ⟨y,hy,rfl⟩
        exact ⟨y,⟨hy,hx.2⟩,rfl⟩
    rw [← e,measure_smul] at h
    exact h
  obtain ⟨s,hs,hi,hDi,_,hOut,ho⟩ := actual_translate_involution μ mg g mD dd
  refine ⟨s,hs,hi,fun x hx => hOut x (fun hy => ?_),ho,?_⟩
  · exact hx (hy.elim (fun hy => bA hy.1) (fun hy => cA (smD hy)))
  · exact hD.trans_le (measure_mono (by
      intro x hx hxx
      have hxx' : s x=x := hxx
      have e := hDi x hx
      rw [hxx'] at e
      exact Set.disjoint_left.1 dd hx ⟨x,hx,e.symm⟩))

end LocalRichness
#print axioms positive_event_has_orbit_involution

end InvariantsUniversality.Transport.Reconstruct


public section
open Set Filter MeasureTheory Function Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
noncomputable section
section GenuineOrbitGroup
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.PseudoMetrizableSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [StandardBorelSpace G]
  [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [MulAction G X]
  {μ : Measure X} [IsFiniteMeasure μ]
  (mAct : Measurable (fun p : G×X => p.1 • p.2))
local notation "AA" => PhysicalAEAuto μ μ
local instance genuinePhysicalGroup : Group AA :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
local notation "FF" => physicalOrbitFullSubgroup (μ:=μ) (ν:=μ)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl mAct

theorem original_orbit_group_admits_cuts : admitsInvolutionCuts μ FF := by
  classical
  intro v vi C mC iC
  obtain ⟨w,wi,hW,_⟩ := cut_physical_involution μ v.val (congrArg Subtype.val vi) mC iC
  have vOrbit := (orbitFull_membership_iff mAct v.val).1 v.property
  have wOrbit : ∀ᵐ x ∂μ,∃ g : G,g • x=w.forward x := by
    filter_upwards [hW,vOrbit] with x hx hv
    have hx' : w.forward x=C.piecewise v.val.forward id x := hx
    by_cases c : x∈C
    · rw [hx',Set.piecewise_eq_of_mem _ _ _ c]
      exact hv
    · rw [hx',Set.piecewise_eq_of_notMem _ _ _ c]
      exact ⟨1,one_smul _ _⟩
  exact ⟨⟨w,(orbitFull_membership_iff mAct w).2 wOrbit⟩,Subtype.ext wi,hW⟩

/-- The orbit-full group built from *all* physical displacements,
not a selected subgroup, is locally moving in the exact sense
needed by the abstract support reconstruction theorem. -/
theorem ergodic_diffuse_full_group_many_involutions
    (pres : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (noAtoms : ∀ x : X, μ {x}=0)
    (erg : ∀ S : Set X, MeasurableSet S → (∀ g : G,g • S=ᵐ[μ]S) → (μ S=0 ∨ μ Sᶜ=0)) :
    manyPhysicalInvolutions μ FF := by
  let : SMulInvariantMeasure G X μ := ⟨fun g _ m => (pres g).measure_preimage m.nullMeasurableSet⟩
  intro A mA ap
  obtain ⟨s,ps,si,sOut,sOrbit,sp⟩ := positive_event_has_orbit_involution μ noAtoms
    (fun g => (pres g).measurable) erg mA ap
  have hSq : s∘s=ᵐ[μ]id := Eventually.of_forall si
  obtain ⟨a,aF,aR⟩ := auto_from_joint_physical_maps (μ:=μ) (ν:=μ)
    Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl s s
    ps.measurable ps.measurable ps.map_eq ps.map_eq (hSq.mono fun _ h => ⟨h,h⟩)
  have orb : ∀ᵐ x ∂μ,∃ g : G,g • x=a.forward x := by
    filter_upwards [aF] with x hx
    exact (by simpa only [hx] using (show ∃ g : G, g • x=s x from
      (sOrbit x).imp (fun _ e => e.symm)))
  let b : FF := ⟨a,(orbitFull_membership_iff mAct a).2 orb⟩
  have aeEq : a.inverse=a.forward := AEEqFun.ext (aR.trans aF.symm)
  have bi : b⁻¹=b := Subtype.ext (physical_forward_ext μ _ _ (by
    change ((a⁻¹).forward:X→X)=ᵐ[μ]a.forward
    rw [physical_forward_inv μ a,aeEq]))
  have mass : μ (movedPoints μ a)≠0 := by
    have ee : movedPoints μ a =ᵐ[μ] {x | s x≠x} := by
      filter_upwards [aF] with x hx
      exact propext (by change a.forward x≠x ↔ s x≠x; rw [hx])
    rw [measure_congr ee]
    exact sp.ne'
  refine ⟨b,(congrArg (fun q : FF => q*b) bi.symm).trans (inv_mul_cancel b),
    fun h => mass ((movedPoints_null_iff μ a).2 (congrArg Subtype.val h)),?_⟩
  filter_upwards [aF] with x hx h
  by_contra hj
  exact h (hx.trans (sOut x hj))

end GenuineOrbitGroup
#print axioms original_orbit_group_admits_cuts
#print axioms ergodic_diffuse_full_group_many_involutions
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsAndUniversality.MeasureGeometry
noncomputable section

section EventAction
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def eventPull (a : X→X) (ha : MeasurePreserving a μ μ) (u : EventMeasureAlgebra μ) :
    EventMeasureAlgebra μ := EventMeasureAlgebra.ofSet μ (ha.measurable u.rep_measurable)

theorem eventPull_ofSet (a : X→X) (ha : MeasurePreserving a μ μ)
    {S : Set X} (mS : MeasurableSet S) :
    eventPull μ a ha (EventMeasureAlgebra.ofSet μ mS) =
      EventMeasureAlgebra.ofSet μ (ha.measurable mS) := by
  apply (EventMeasureAlgebra.ofSet_eq_iff μ _ _).2
  exact (eventMeasureAlgebra_rep_ofSet_ae mS).comp_tendsto ha.quasiMeasurePreserving.tendsto_ae

theorem eventPull_mono (a : X→X) (ha : MeasurePreserving a μ μ) :
    Monotone (eventPull μ a ha) := by
  intro u v hv
  change μ.restrict (a⁻¹' u.rep) ≤ μ.restrict (a⁻¹' v.rep)
  apply (restrict_le_iff_event_aeLE μ (ha.measurable u.rep_measurable)
    (ha.measurable v.rep_measurable)).2
  change u.val ≤ v.val at hv
  rw [u.rep_restrict,v.rep_restrict] at hv
  have h : ∀ᵐ x ∂μ, x∈u.rep → x∈v.rep :=
    (restrict_le_iff_event_aeLE _ u.rep_measurable v.rep_measurable).1 hv
  exact ha.quasiMeasurePreserving.ae h

private theorem eventPull_left_inverse (a b : X→X) (ha : MeasurePreserving a μ μ)
    (hb : MeasurePreserving b μ μ) (hab : a∘b=ᵐ[μ]id) :
    Function.LeftInverse (eventPull μ b hb) (eventPull μ a ha) := by
  intro u
  obtain ⟨S,mS,hS⟩ := u.property
  rw [show u=EventMeasureAlgebra.ofSet μ mS from Subtype.ext hS,
    eventPull_ofSet,eventPull_ofSet]
  apply (EventMeasureAlgebra.ofSet_eq_iff μ _ _).2
  filter_upwards [hab] with x hx
  change (a (b x)∈S)=(x∈S)
  exact congrArg (fun z=>z∈S) hx

variable [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
local instance : Group (PhysicalAEAuto μ μ) :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

/-- Covariant action on the original event algebra: apply inverse-image
under the inverse physical point map. -/
def physicalEventAction (a : PhysicalAEAuto μ μ) : EventMeasureAlgebra μ≃o EventMeasureAlgebra μ where
  toFun := eventPull μ a.inverse (inversePreserves μ a)
  invFun := eventPull μ a.forward (forwardPreserves μ a)
  left_inv := eventPull_left_inverse μ _ _ _ _ a.inv_fwd
  right_inv := eventPull_left_inverse μ _ _ _ _ a.fwd_inv
  map_rel_iff' := by
    intro u v
    change eventPull μ a.inverse (inversePreserves μ a) u ≤
      eventPull μ a.inverse (inversePreserves μ a) v ↔ u≤v
    constructor
    · intro h
      have q := eventPull_mono μ a.forward (forwardPreserves μ a) h
      rw [eventPull_left_inverse μ _ _ _ _ a.inv_fwd u,
        eventPull_left_inverse μ _ _ _ _ a.inv_fwd v] at q
      exact q
    · intro h
      exact eventPull_mono μ a.inverse (inversePreserves μ a) h

omit [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem physicalEventAction_symm_ofSet (a : PhysicalAEAuto μ μ)
    {S : Set X} (mS : MeasurableSet S) :
    (physicalEventAction μ a).symm (EventMeasureAlgebra.ofSet μ mS) =
      EventMeasureAlgebra.ofSet μ (a.forward.measurable mS) :=
  eventPull_ofSet μ _ (forwardPreserves μ a) mS

variable [MeasurableEq X]
omit [IsFiniteMeasure μ] in
theorem physicalEventAction_support (a b : PhysicalAEAuto μ μ) :
    physicalEventAction μ a (physicalEventSupport μ b)=physicalEventSupport μ (a*b*a⁻¹) := by
  change eventPull μ _ (inversePreserves μ a) (EventMeasureAlgebra.ofSet μ (measurableSet_movedPoints μ b)) = _
  rw [eventPull_ofSet]
  apply (EventMeasureAlgebra.ofSet_eq_iff μ _ _).2
  exact (movedPoints_conj μ a b).symm

end EventAction

theorem orderIso_ext_of_dense_labels {A B L : Type*}
    [CompleteBooleanAlgebra A] [PartialOrder B]
    (a : L→A) (hd : ∀ u : A, u≠⊥ → ∃ i, a i≠⊥ ∧ a i≤u)
    (F G : A≃o B) (h : ∀ i, F (a i)=G (a i)) :
    F=G := by
  have hs (v : B) : F.symm v=G.symm v := by
    apply events_ext_of_order_dense a hd
    intro i
    calc
      a i≤F.symm v ↔ F (a i)≤v := by
        simpa only [F.apply_symm_apply] using (F.le_iff_le (x:=a i) (y:=F.symm v)).symm
      _ ↔ G (a i)≤v := by rw [h i]
      _ ↔ a i≤G.symm v := by
        simpa only [G.apply_symm_apply] using (G.le_iff_le (x:=a i) (y:=G.symm v))
  apply OrderIso.ext
  funext x
  have h' := congrArg G (hs (F x))
  rw [F.symm_apply_apply,G.apply_symm_apply] at h'
  exact h'.symm

end
end InvariantsUniversality.Transport.Reconstruct
public section
open Set Filter MeasureTheory Function MeasurableSpace
open scoped ENNReal
open InvariantsAndUniversality.MeasureGeometry
namespace InvariantsUniversality.Transport.Reconstruct
noncomputable section

private lemma all_bool_sets (R : Set Bool) :
    R=∅ ∨ R=univ ∨ R={true} ∨ R={false} := by
  by_cases t : true∈R <;> by_cases f : false∈R
  · right; left; ext b; cases b <;> simp [t,f]
  · right; right; left; ext b; cases b <;> simp [t,f]
  · right; right; right; ext b; cases b <;> simp [t,f]
  · left; ext b; cases b <;> simp [t,f]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem event_ofSet_compl {S : Set X} (h : MeasurableSet S) :
    EventMeasureAlgebra.ofSet μ h.compl=(EventMeasureAlgebra.ofSet μ h)ᶜ := by
  have hC : IsCompl (EventMeasureAlgebra.ofSet μ h) (EventMeasureAlgebra.ofSet μ h.compl) := by
    constructor
    · rw [disjoint_iff,EventMeasureAlgebra.ofSet_inf]
      simpa only [inter_compl_self] using EventMeasureAlgebra.ofSet_bot μ
    · rw [codisjoint_iff,EventMeasureAlgebra.ofSet_sup]
      simpa only [union_compl_self] using EventMeasureAlgebra.ofSet_top μ
  exact hC.right_unique isCompl_compl

private theorem iso_event_compl (T : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (a : EventMeasureAlgebra μ) : T aᶜ = (T a)ᶜ :=
  ((isCompl_compl : IsCompl a aᶜ).map T).right_unique isCompl_compl

set_option maxHeartbeats 2500000 in
/-- A Boolean order isomorphism of the original event quotients has a
literal Borel realization on all source events. The realization is
nonsingular and is a measure-class isomorphism once both orientations
are taken. -/
theorem realizes_event_orderIso
    [StandardBorelSpace X] [Nonempty X] (T : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) :
    ∃ F : Y→X, ∃ mF : Measurable F, ∀ (B : Set X) (mB : MeasurableSet B),
      T (EventMeasureAlgebra.ofSet μ mB) = EventMeasureAlgebra.ofSet ν (mF mB) := by
  classical
  let K := ℕ→Bool
  let m0 : MeasurableSpace K := inferInstance
  obtain ⟨f,mf,inj⟩ := measurable_injection_nat_bool_of_countablySeparated X
  have eF := mf.measurableEmbedding inj
  let C (n : ℕ) : Set K := {u | u n=true}
  have mC (n : ℕ) : MeasurableSet (C n) := (measurable_pi_apply n) (.singleton _)
  let B (n : ℕ) := T (EventMeasureAlgebra.ofSet μ (mf (mC n)))
  let g (y : Y) (n : ℕ) : Bool := decide (y∈(B n).rep)
  have mg : Measurable g := by
    apply measurable_pi_iff.2
    intro n
    have h : Measurable ((B n).rep.piecewise (fun _ : Y => true) (fun _ => false)) :=
      Measurable.piecewise ((B n).rep_measurable) measurable_const measurable_const
    convert h using 1
    funext y
    by_cases hy : y∈(B n).rep <;> simp [g,hy]
  have gC (n : ℕ) : g ⁻¹' C n = (B n).rep := by
    ext y
    change decide (y∈(B n).rep)=true ↔ _
    simp
  let box : ULift.{0} (MeasurableSpace K) :=
    ULift.up {
      MeasurableSet' := fun S => ∃ hS : @MeasurableSet K m0 S,
        T (EventMeasureAlgebra.ofSet μ (mf hS))=EventMeasureAlgebra.ofSet ν (mg hS)
      measurableSet_empty := by
        refine ⟨MeasurableSet.empty,?_⟩
        simp only [preimage_empty,EventMeasureAlgebra.ofSet_bot,T.map_bot]
      measurableSet_compl := by
        rintro S ⟨mS,hS⟩
        refine ⟨mS.compl,?_⟩
        change T (EventMeasureAlgebra.ofSet μ (mf mS).compl)=EventMeasureAlgebra.ofSet ν (mg mS).compl
        rw [event_ofSet_compl (mf mS),event_ofSet_compl (mg mS),iso_event_compl,hS]
      measurableSet_iUnion := by
        intro S hS
        choose mS eS using hS
        refine ⟨MeasurableSet.iUnion mS,?_⟩
        have ea : EventMeasureAlgebra.ofSet μ (mf (MeasurableSet.iUnion mS)) =
            EventMeasureAlgebra.ofSet μ (MeasurableSet.iUnion (fun i => mf (mS i))) := by
          apply Subtype.ext
          change μ.restrict (f⁻¹' (⋃ i,S i))=μ.restrict (⋃ i,f⁻¹' S i)
          rw [preimage_iUnion]
        have eb : EventMeasureAlgebra.ofSet ν (mg (MeasurableSet.iUnion mS)) =
            EventMeasureAlgebra.ofSet ν (MeasurableSet.iUnion (fun i => mg (mS i))) := by
          apply Subtype.ext
          change ν.restrict (g⁻¹' (⋃ i,S i))=ν.restrict (⋃ i,g⁻¹' S i)
          rw [preimage_iUnion]
        rw [ea,eb,← eventMeasureAlgebra_iSup_ofSet,← eventMeasureAlgebra_iSup_ofSet,T.map_iSup]
        congr 1
        funext i
        exact eS i }
  have hc (n : ℕ) : @MeasurableSet K box.down (C n) := by
    refine ⟨mC n,?_⟩
    change B n = _
    apply Subtype.ext
    exact (B n).rep_restrict.trans (congrArg (fun E=>ν.restrict E) (gC n).symm)
  have incl : m0≤box.down := by
    change (@MeasurableSpace.pi ℕ (fun _ => Bool) _) ≤ box.down
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro S ⟨n,R,_,rfl⟩
    rcases all_bool_sets R with h | h | h | h <;> rw [h]
    · rw [preimage_empty]
      exact box.down.measurableSet_empty
    · rw [preimage_univ]
      exact @MeasurableSet.univ _ box.down
    · exact hc n
    · have ee : (fun u : K=>u n)⁻¹' {false}=(C n)ᶜ := by
        ext u
        change (u n=false)↔(¬u n=true)
        cases u n <;> simp
      rw [ee]
      exact box.down.measurableSet_compl _ (hc n)
  have hGood (S : Set K) (mK : @MeasurableSet K m0 S) :
      T (EventMeasureAlgebra.ofSet μ (mf mK))=EventMeasureAlgebra.ofSet ν (mg mK) := by
    have H : @MeasurableSet K box.down S := incl S mK
    change ∃ h : @MeasurableSet K m0 S,
      T (EventMeasureAlgebra.ofSet μ (mf h))=EventMeasureAlgebra.ofSet ν (mg h) at H
    obtain ⟨_,h⟩ := H
    exact h
  have mfRange : @MeasurableSet K m0 (range f) := eF.measurableSet_range
  have hConull : g⁻¹' range f =ᵐ[ν] (univ:Set Y) := by
    apply (EventMeasureAlgebra.ofSet_eq_iff ν (mg mfRange) MeasurableSet.univ).1
    rw [EventMeasureAlgebra.ofSet_top,← hGood _ mfRange]
    have e : f⁻¹' range f=(univ:Set X) := eq_univ_of_forall fun x => ⟨x,rfl⟩
    have he : EventMeasureAlgebra.ofSet μ (mf mfRange)=⊤ := by
      rw [← EventMeasureAlgebra.ofSet_top μ]
      apply (EventMeasureAlgebra.ofSet_eq_iff μ (mf mfRange) MeasurableSet.univ).2
      exact e ▸ EventuallyEq.rfl
    rw [he,T.map_top]
  obtain ⟨l,ml,e⟩ := eF.exists_measurable_extend measurable_id (fun _ => inferInstance)
  refine ⟨l∘g,ml.comp mg,fun D mD => ?_⟩
  have mfD : @MeasurableSet K m0 (f '' D) := eF.measurableSet_image.2 mD
  have eD : f⁻¹' (f '' D)=D := inj.preimage_image _
  have hL : g⁻¹' (f '' D) =ᵐ[ν] (l∘g)⁻¹' D := by
    filter_upwards [hConull] with x hx
    obtain ⟨y,hy⟩ : g x∈range f := by exact hx.symm ▸ (show x∈(univ:Set Y) from mem_univ x)
    have eq : l (f y)=y := congrFun e y
    apply propext
    change g x∈f '' D ↔ l (g x)∈D
    rw [← hy,eq]
    exact inj.mem_set_image
  have hSrc : EventMeasureAlgebra.ofSet μ mD=EventMeasureAlgebra.ofSet μ (mf mfD) :=
    (EventMeasureAlgebra.ofSet_eq_iff μ mD (mf mfD)).2 (EventuallyEq.of_eq eD.symm)
  rw [hSrc,hGood (f '' D) mfD]
  exact (EventMeasureAlgebra.ofSet_eq_iff ν (mg mfD) ((ml.comp mg) mD)).2 hL

#print axioms realizes_event_orderIso
section ExactEventSpatialIso
variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
theorem ae_eq_of_same_borel_preimages {W : Type*} [MeasurableSpace W]
    {ρ : Measure W} {f h : W→X}
    (agreement : ∀ S : Set X, MeasurableSet S → f⁻¹' S =ᵐ[ρ] h⁻¹' S) :
    f=ᵐ[ρ]h := by
  obtain ⟨r,mr,ir⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let C (n : ℕ) : Set X := {x | r x n=true}
  have mC (n : ℕ) : MeasurableSet (C n) := ((measurable_pi_apply n).comp mr) (.singleton _)
  have ac (n : ℕ) := agreement (C n) (mC n)
  filter_upwards [ae_all_iff.2 ac] with x hEq
  apply ir
  funext i
  specialize hEq i
  change (r (f x) i=true)=(r (h x) i=true) at hEq
  cases a : r (f x) i <;> cases b : r (h x) i <;> simp_all

set_option maxHeartbeats 1800000 in
/-- Two Borel maps implementing the two directions of an order
isomorphism of event algebras are actual a.e. inverses, with both
pushforwards preserving the original null ideals. -/
theorem event_orderIso_realized_by_spatial_equivalence
    (T : EventMeasureAlgebra μ≃o EventMeasureAlgebra ν) :
    ∃ (f : X→Y) (g : Y→X) (mf : Measurable f) (mg : Measurable g),
      μ.map f≪ν ∧ ν.map g≪μ ∧
      (g∘f:X→X)=ᵐ[μ]id ∧ (f∘g:Y→Y)=ᵐ[ν]id ∧
      (∀ (S : Set X) (mS : MeasurableSet S), T (EventMeasureAlgebra.ofSet μ mS)
        = EventMeasureAlgebra.ofSet ν (mg mS)) ∧
      (∀ (S : Set Y) (mS : MeasurableSet S), T.symm (EventMeasureAlgebra.ofSet ν mS)
        = EventMeasureAlgebra.ofSet μ (mf mS)) := by
  obtain ⟨g,mg,hg⟩ := realizes_event_orderIso T
  obtain ⟨f,mf,hf⟩ := realizes_event_orderIso T.symm
  refine ⟨f,g,mf,mg,?_,?_,?_,?_,hg,hf⟩
  · intro B hB
    apply measure_mono_null (subset_toMeasurable ν B)
    rw [Measure.map_apply mf (measurableSet_toMeasurable ν B)]
    apply (eventMeasureAlgebra_ofSet_eq_bot_iff (mf (measurableSet_toMeasurable ν B))).1
    rw [← hf _ (measurableSet_toMeasurable ν B)]
    rw [(eventMeasureAlgebra_ofSet_eq_bot_iff (measurableSet_toMeasurable ν B)).2
      ((measure_toMeasurable B).trans hB),T.symm.map_bot]
  · intro B hB
    apply measure_mono_null (subset_toMeasurable μ B)
    rw [Measure.map_apply mg (measurableSet_toMeasurable μ B)]
    apply (eventMeasureAlgebra_ofSet_eq_bot_iff (mg (measurableSet_toMeasurable μ B))).1
    rw [← hg _ (measurableSet_toMeasurable μ B)]
    rw [(eventMeasureAlgebra_ofSet_eq_bot_iff (measurableSet_toMeasurable μ B)).2
      ((measure_toMeasurable B).trans hB),T.map_bot]
  · apply ae_eq_of_same_borel_preimages
    intro S mS
    change f⁻¹' (g⁻¹' S)=ᵐ[μ]S
    apply (EventMeasureAlgebra.ofSet_eq_iff μ (mf (mg mS)) mS).1
    rw [← hf _ (mg mS),← hg _ mS,T.symm_apply_apply]
  · apply ae_eq_of_same_borel_preimages
    intro S mS
    change g⁻¹' (f⁻¹' S)=ᵐ[ν]S
    apply (EventMeasureAlgebra.ofSet_eq_iff ν (mg (mf mS)) mS).1
    rw [← hg _ (mf mS),← hf _ mS,T.apply_symm_apply]

end ExactEventSpatialIso
#print axioms event_orderIso_realized_by_spatial_equivalence

end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
section SpatialImplementation
variable {X : Type*} [MeasurableSpace X] [CountablySeparated X] [TopologicalSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X] [MeasurableEq X] (μ : Measure X) [IsFiniteMeasure μ]
variable {Y : Type*} [MeasurableSpace Y] [CountablySeparated Y] [TopologicalSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] (ν : Measure Y) [IsFiniteMeasure ν]
local instance : Group (PhysicalAEAuto μ μ) :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
local instance : Group (PhysicalAEAuto ν ν) :=
  PhysicalAEAuto.group Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl

omit [CountablySeparated X] [StandardBorelSpace X] [Nonempty X]
  [CountablySeparated Y] [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure ν] in
theorem eventIso_intertwines {H : Subgroup (PhysicalAEAuto μ μ)}
    {K : Subgroup (PhysicalAEAuto ν ν)}
    (manyH : manyPhysicalInvolutions μ H) (e : H≃*K)
    (T : EventMeasureAlgebra μ≃o EventMeasureAlgebra ν)
    (hT : ∀ v : H, v*v=1 → T (physicalEventSupport μ v.val)=physicalEventSupport ν (e v).val)
    (a : H) :
    (physicalEventAction μ a.val).trans T = T.trans (physicalEventAction ν (e a).val) := by
  apply orderIso_ext_of_dense_labels
    (fun i : {v : H // v*v=1} => physicalEventSupport μ i.val.val)
    (density_of_event_supports μ manyH)
  intro i
  let v : H := i.val
  have hv : v*v=1 := i.property
  have hcon : (a*v*a⁻¹)*(a*v*a⁻¹)=1 := by
    calc
      _ = a*(v*v)*a⁻¹ := by group
      _ = 1 := by simp [hv]
  change T (physicalEventAction μ a.val (physicalEventSupport μ v.val)) =
    physicalEventAction ν (e a).val (T (physicalEventSupport μ v.val))
  rw [physicalEventAction_support,← show (a*v*a⁻¹).val = a.val*v.val*a.val⁻¹ from rfl,
    hT _ hcon,hT _ hv,physicalEventAction_support]
  have hmap : e (a*v*a⁻¹)=e a*e v*(e a)⁻¹ := by rw [map_mul,map_mul,map_inv]
  exact congrArg (fun w : K => physicalEventSupport ν w.val) hmap

theorem eventIso_spatial_implementation
    {H : Subgroup (PhysicalAEAuto μ μ)} {K : Subgroup (PhysicalAEAuto ν ν)}
    (manyH : manyPhysicalInvolutions μ H) (cutH : admitsInvolutionCuts μ H)
    (manyK : manyPhysicalInvolutions ν K) (cutK : admitsInvolutionCuts ν K)
    (e : H≃*K) :
    ∃ f : X→Y, ∃ g : Y→X, Measurable f ∧ Measurable g ∧
      μ.map f≪ν ∧ ν.map g≪μ ∧ (g∘f:X→X)=ᵐ[μ]id ∧ (f∘g:Y→Y)=ᵐ[ν]id ∧
      (∀ a : H, f∘a.val.forward=ᵐ[μ](e a).val.forward∘f) ∧
      (∀ b : K, g∘b.val.forward=ᵐ[ν](e.symm b).val.forward∘g) := by
  obtain ⟨T,hT,_⟩ := reconstruct_event_order_of_abstract_iso μ ν manyH cutH manyK cutK e
  obtain ⟨f,g,mf,mg,af,ag,fg,gf,hg,hf⟩ := event_orderIso_realized_by_spatial_equivalence T
  refine ⟨f,g,mf,mg,af,ag,fg,gf,?_,?_⟩
  · intro a
    have J := congrArg OrderIso.symm (eventIso_intertwines μ ν manyH e T hT a)
    have eqOn (U : EventMeasureAlgebra ν) :
        (physicalEventAction μ a.val).symm (T.symm U) =
          T.symm ((physicalEventAction ν (e a).val).symm U) := congrFun (congrArg DFunLike.coe J) U
    apply ae_eq_of_same_borel_preimages
    intro S mS
    have h := eqOn (EventMeasureAlgebra.ofSet ν mS)
    rw [hf _ mS,physicalEventAction_symm_ofSet,physicalEventAction_symm_ofSet,
      hf _ ((e a).val.forward.measurable mS)] at h
    exact (EventMeasureAlgebra.ofSet_eq_iff μ _ _).1 h
  · intro b
    have hT' (v : K) (hv : v*v=1) :
        T.symm (physicalEventSupport ν v.val)=physicalEventSupport μ (e.symm v).val := by
      have h0 : e.symm v * e.symm v=1 := by rw [← map_mul,hv,map_one]
      have h1 := congrArg T.symm (hT (e.symm v) h0)
      rw [T.symm_apply_apply,e.apply_symm_apply] at h1
      exact h1.symm
    have J := congrArg OrderIso.symm (eventIso_intertwines ν μ manyK e.symm T.symm hT' b)
    have eqOn (U : EventMeasureAlgebra μ) :
        (physicalEventAction ν b.val).symm (T U) =
          T ((physicalEventAction μ (e.symm b).val).symm U) := congrFun (congrArg DFunLike.coe J) U
    apply ae_eq_of_same_borel_preimages
    intro S mS
    have h := eqOn (EventMeasureAlgebra.ofSet μ mS)
    rw [hg _ mS,physicalEventAction_symm_ofSet,physicalEventAction_symm_ofSet,
      hg _ ((e.symm b).val.forward.measurable mS)] at h
    exact (EventMeasureAlgebra.ofSet_eq_iff ν _ _).1 h
end SpatialImplementation
#print axioms eventIso_spatial_implementation
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set
open scoped ENNReal Pointwise
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsAndUniversality.MeasureGeometry
noncomputable section

theorem probability_eq_of_absolute_continuity_and_group_ergodicity
    {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ q : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (ac : q≪μ)
    (pm : ∀ g : G, MeasurePreserving (fun x : X=>g • x) μ μ)
    (pq : ∀ g : G, MeasurePreserving (fun x : X=>g • x) q q)
    (erg : ∀ S : Set X, MeasurableSet S →
      (∀ g : G,g • S=ᵐ[μ]S) → (μ S=0 ∨ μ Sᶜ=0)) :
    q=μ := by
  let d := q.rnDeriv μ
  have md : Measurable d := Measure.measurable_rnDeriv _ _
  have dq : μ.withDensity d=q := Measure.withDensity_rnDeriv_eq _ _ ac
  have eq (g : G) : d∘(fun x : X=>g • x)=ᵐ[μ]d := by
    let s : X→X := fun x=>g • x
    let E : X≃ᵐX :=
      { toEquiv := MulAction.toPerm g
        measurable_toFun := (pm g).measurable
        measurable_invFun := (pm g⁻¹).measurable }
    have hs : MeasurableEmbedding s := E.measurableEmbedding
    have hd : μ.withDensity (d∘s)=q := by
      apply hs.map_injective
      rw [map_withDensity_pullback_exact (pm g).measurable μ md,
        (pm g).map_eq,dq,(pq g).map_eq]
    exact (withDensity_eq_iff_of_sigmaFinite (md.comp (pm g).measurable).aemeasurable
      md.aemeasurable).1 (hd.trans dq.symm)
  let S := {x | (1:ℝ≥0∞)<d x}
  have mS : MeasurableSet S := measurableSet_lt measurable_const md
  have hi (g : G) : g • S=ᵐ[μ]S := by
    filter_upwards [eq g⁻¹] with x e
    apply propext
    rw [mem_smul_set_iff_inv_smul_mem]
    change 1<d (g⁻¹ • x) ↔ 1<d x
    rw [show d (g⁻¹ • x)=d x from e]
  have hL : (∫⁻ x,d x ∂μ)=1 := by
    have h := congrArg (fun (p : Measure X) => p univ) dq
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] using h
  have hC : (∫⁻ _ : X,(1:ℝ≥0∞) ∂μ)=1 := by simp
  have deq : d=ᵐ[μ](fun _=>1) := by
    rcases erg S mS hi with z | z
    · have h : d ≤ᵐ[μ] (fun _=>1) := by
        have h0 : ∀ᵐ x ∂μ,x∉S := by
          rw [ae_iff]
          simpa only [not_not,Set.ofPred_mem_eq] using z
        exact h0.mono (fun x hx => le_of_not_gt hx)
      exact (lintegral_eq_iff_ae_eq_of_ae_le (hL.trans_ne ENNReal.one_ne_top)
        measurable_const.aemeasurable h).1 (hL.trans hC.symm)
    · have h : (fun _=>1) ≤ᵐ[μ] d := by
        have h0 : ∀ᵐ x ∂μ,x∈S := by rwa [ae_iff]
        exact h0.mono (fun x hx => (show (1:ℝ≥0∞)<d x from hx).le)
      exact ((lintegral_eq_iff_ae_eq_of_ae_le (hC.trans_ne ENNReal.one_ne_top)
        md.aemeasurable h).1 (hC.trans hL.symm)).symm
  rw [← dq,withDensity_congr_ae deq]
  exact withDensity_one

set_option linter.unusedSectionVars false in
theorem pushforward_invariant_by_equivariant_maps
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X→Y} (mf : Measurable f) {a : X→X}
    (ha : MeasurePreserving a μ μ) {b : Y→Y} (mb : Measurable b)
    (h : f∘a=ᵐ[μ]b∘f) : MeasurePreserving b (μ.map f) (μ.map f) := by
  refine ⟨mb,?_⟩
  rw [Measure.map_map mb mf,← Measure.map_congr h,← Measure.map_map mf ha.measurable,ha.map_eq]

#print axioms probability_eq_of_absolute_continuity_and_group_ergodicity
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
section OriginalActionImplementation
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] [MulAction G X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))
  (pres : ∀ g : G, MeasurePreserving (fun x : X=>g • x) μ μ)
local notation "HX" => physicalOrbitFullSubgroup (μ:=μ) (ν:=μ)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl mAct

include pres in
theorem original_translation_in_orbit_group (g : G) :
    ∃ v : HX, (v.val.forward : X→X)=ᵐ[μ](fun x=>g • x) := by
  let f : X→X := fun x=>g • x
  let b : X→X := fun x=>g⁻¹ • x
  obtain ⟨a,ha,_⟩ := auto_from_joint_physical_maps (μ:=μ) (ν:=μ)
    Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl f b
    (pres g).measurable (pres g⁻¹).measurable (pres g).map_eq (pres g⁻¹).map_eq
    (Eventually.of_forall (fun x => ⟨smul_inv_smul g x,inv_smul_smul g x⟩))
  have h : ∀ᵐ x ∂μ,∃ g : G,g • x=a.forward x := ha.mono (fun _ hx => ⟨g,hx.symm⟩)
  exact ⟨⟨a,(orbitFull_membership_iff mAct a).2 h⟩,ha⟩

variable {J Y : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [PolishSpace J]
  [MeasurableSpace J] [BorelSpace J] [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y]
  [BorelSpace Y] [MulAction J Y]
  (ν : Measure Y) [IsProbabilityMeasure ν]
  (nAct : Measurable (fun p : J×Y=>p.1 • p.2))
  (nPres : ∀ g : J, MeasurePreserving (fun y : Y=>g • y) ν ν)
local notation "HY" => physicalOrbitFullSubgroup (μ:=ν) (ν:=ν)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl nAct

include pres nPres in
/-- Every abstract group isomorphism of the original ergodic atomless
orbit-full groups has a spatial probability-preserving implementer.
The relation-reflection clause is isolated separately. -/
theorem original_abstract_fullGroup_iso_is_spatial_pmp
    (atX : ∀ x : X,μ {x}=0) (atY : ∀ y : Y,ν {y}=0)
    (ergX : ∀ S : Set X, MeasurableSet S →
      (∀ g : G,g • S=ᵐ[μ]S) → (μ S=0 ∨ μ Sᶜ=0))
    (ergY : ∀ S : Set Y, MeasurableSet S →
      (∀ g : J,g • S=ᵐ[ν]S) → (ν S=0 ∨ ν Sᶜ=0))
    (e : HX≃*HY) :
    ∃ f : X→Y, ∃ g : Y→X, MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
      (g∘f:X→X)=ᵐ[μ]id ∧ (f∘g:Y→Y)=ᵐ[ν]id ∧
      (∀ a : HX, f∘a.val.forward=ᵐ[μ](e a).val.forward∘f) ∧
      (∀ b : HY, g∘b.val.forward=ᵐ[ν](e.symm b).val.forward∘g) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  obtain ⟨f,g,mf,mg,af,ag,gf,fg,hf,hg⟩ := eventIso_spatial_implementation μ ν
    (ergodic_diffuse_full_group_many_involutions (μ:=μ) mAct pres atX ergX)
    (original_orbit_group_admits_cuts (μ:=μ) mAct)
    (ergodic_diffuse_full_group_many_involutions (μ:=ν) nAct nPres atY ergY)
    (original_orbit_group_admits_cuts (μ:=ν) nAct) e
  have fAct (j : J) : MeasurePreserving (fun y : Y=>j • y) (μ.map f) (μ.map f) := by
    obtain ⟨b,hb⟩ := original_translation_in_orbit_group ν nAct nPres j
    have r := hf (e.symm b)
    rw [e.apply_symm_apply] at r
    apply pushforward_invariant_by_equivariant_maps μ mf
      (forwardPreserves μ (e.symm b).val) (nPres j).measurable
    exact r.trans (hb.comp_tendsto (QuasiMeasurePreserving.tendsto_ae ⟨mf,af⟩))
  have gAct (j : G) : MeasurePreserving (fun x : X=>j • x) (ν.map g) (ν.map g) := by
    obtain ⟨a,ha⟩ := original_translation_in_orbit_group μ mAct pres j
    have r := hg (e a)
    rw [e.symm_apply_apply] at r
    apply pushforward_invariant_by_equivariant_maps ν mg
      (forwardPreserves ν (e a).val) (pres j).measurable
    exact r.trans (ha.comp_tendsto (QuasiMeasurePreserving.tendsto_ae ⟨mg,ag⟩))
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  exact ⟨f,g,⟨mf,probability_eq_of_absolute_continuity_and_group_ergodicity ν (μ.map f)
    af nPres fAct ergY⟩,⟨mg,probability_eq_of_absolute_continuity_and_group_ergodicity μ (ν.map g)
    ag pres gAct ergX⟩,gf,fg,hf,hg⟩

end OriginalActionImplementation
#print axioms original_abstract_fullGroup_iso_is_spatial_pmp
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.OddCorrection
open InvariantsUniversality.Transport.OddDiffuse
open InvariantsUniversality.Transport.SharpRepair

section BorelComparison
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] [MulAction G X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))
  (pres : ∀ g : G, MeasurePreserving (fun x : X=>g • x) μ μ)
  (E : Setoid X) (mE : MeasurableSet {z : X×X | E.r z.1 z.2})

include mAct pres mE in
/-- The exact conull-square criterion for a Borel target equivalence,
using the physical involution test, and without assuming that the
source orbit relation is Borel. -/
theorem borel_target_square_iff_actual_involution_tests :
    (∃ C : Set X, MeasurableSet C ∧ μ Cᶜ=0 ∧
      ∀ x∈C, ∀ y∈C, PhysicalOrbit (G:=G) x y → E.r x y) ↔
    (∀ t : X→X, MeasurePreserving t μ μ → Involutive t →
      (∀ x,PhysicalOrbit (G:=G) x (t x)) → ∀ᵐ x ∂μ,E.r x (t x)) := by
  constructor
  · rintro ⟨C,mC,hC,hCover⟩ t ht _ hT
    have h : ∀ᵐ x ∂μ,x∈C := by rwa [ae_iff]
    filter_upwards [h,ht.quasiMeasurePreserving.ae h] with x hx htx
    exact hCover x hx (t x) htx (hT x)
  · intro h
    obtain ⟨f,t,_,ht,_,ti,_,tO,hfs,_,_,_,hr,_⟩ :=
      printed_spatial_action_odd_correction μ mAct pres E mE
    have tz : violationScore μ E t=0 := ae_iff.1 (h t ht ti tO)
    rw [tz,ENNReal.toReal_zero,hfs] at hr
    have b0 : physicalEdgeValue G μ E=0 := by
      have bb : physicalEdgeValue G μ E≤1 := by
        apply iSup_le
        intro q
        exact (by simpa only [Measure.fst_apply MeasurableSet.univ,preimage_univ,measure_univ]
          using q.property.1 univ)
      have hh : (physicalEdgeValue G μ E).toReal=0 := by
        have hn : 0 ≤ (physicalEdgeValue G μ E).toReal := ENNReal.toReal_nonneg
        linarith
      exact ((ENNReal.toReal_eq_zero_iff _).1 hh).resolve_right
        (ne_of_lt (bb.trans_lt ENNReal.one_lt_top))
    let S := actionOddEdges (G:=G) E
    obtain ⟨A,B,mA,mB,a0,b1,cov⟩ := analytic_physical_polar_covered_by_null_strips
      S (actionOddEdges_analytic mAct E mE) μ μ (fun q _ q1 q2 qr => by
        exact bot_unique ((le_iSup (fun r : {r : Measure (X×X) // r.fst≤μ ∧ r.snd≤μ ∧
          ∀ᵐ z ∂r,orbitMultipartiteEdge (G:=G) E z.1 z.2} => r.val univ)
          ⟨q,q1,q2,qr⟩).trans_eq b0))
    refine ⟨(A∪B)ᶜ,(mA.union mB).compl,?_,?_⟩
    · rw [compl_compl]
      exact measure_union_null a0 b1
    · intro x hx y hy xy
      by_contra hE
      obtain ⟨g,hg⟩ := xy
      have hxy : (x,y)∈S := ⟨⟨g,hg⟩,hE⟩
      rcases cov hxy with hA | hB
      · exact hx (Or.inl hA.1)
      · exact hy (Or.inr hB.2)

end BorelComparison
#print axioms borel_target_square_iff_actual_involution_tests
end InvariantsUniversality.Transport.Reconstruct

public section
open Function Set Filter Topology MeasureTheory MeasurableSpace
namespace InvariantsUniversality.Transport.Reconstruct
noncomputable section
set_option maxHeartbeats 3200000 in
/-- Closed-set choice from joint open-hit tests; the result agrees
on identical closed fibres, irrespective of their input names. -/
theorem measurable_canonical_closed_choice {T P : Type*} [MeasurableSpace T]
    [MetricSpace P] [CompleteSpace P] [SecondCountableTopology P] [Nonempty P]
    [MeasurableSpace P] [BorelSpace P]
    (F : T→Set P) (cF : ∀ x,IsClosed (F x)) (nF : ∀ x,(F x).Nonempty)
    (mF : ∀ (U : Set P),IsOpen U → MeasurableSet {x | (F x ∩ U).Nonempty}) :
    ∃ c : T→P, Measurable c ∧ (∀ x,c x∈F x) ∧
      ∀ x y,F x=F y → c x=c y := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq P
  let r (n : ℕ) : ℝ := (1/2)^n
  have rp (n : ℕ) : 0<r n := pow_pos (by norm_num) _
  have rn (n : ℕ) : r (n+1)≤r n := by
    change ((1/2:ℝ)^(n+1))≤(1/2)^n
    rw [pow_succ]
    nlinarith [rp n]
  let Hit (n : ℕ) (x : T) (k : ℕ) := (F x ∩ Metric.ball (d k) (r n)).Nonempty
  have mh (n k : ℕ) : MeasurableSet {x | Hit n x k} := mF _ Metric.isOpen_ball
  have hnear (y : P) {ε : ℝ} (hε : 0<ε) : ∃ k,dist (d k) y<ε := by
    obtain ⟨z,hz,⟨k,rfl⟩⟩ := hd.inter_open_nonempty (Metric.ball y ε)
      Metric.isOpen_ball ⟨y,Metric.mem_ball_self hε⟩
    exact ⟨k,hz⟩
  have h0 (x : T) : ∃ k,Hit 0 x k := by
    obtain ⟨y,hy⟩ := nF x
    obtain ⟨k,hk⟩ := hnear y (rp 0)
    exact ⟨k,⟨y,hy,by exact Metric.mem_ball.2 (by rwa [dist_comm])⟩⟩
  let next (n : ℕ) (x : T) (j k : ℕ) :=
    Hit (n+1) x k ∧ dist (d k) (d j) < 2*r n
  have hex (n : ℕ) (x : T) (j : ℕ) (h : Hit n x j) : ∃ k,next n x j k := by
    obtain ⟨y,hy,hb⟩ := h
    obtain ⟨k,hk⟩ := hnear y (rp (n+1))
    refine ⟨k,⟨y,hy,Metric.mem_ball.2 (by rwa [dist_comm])⟩,?_⟩
    have hh := (dist_triangle (d k) y (d j))
    have hyj : dist y (d j)<r n := Metric.mem_ball.mp hb
    linarith [rn n]
  let pick (x : T) (n : ℕ) : {k : ℕ // Hit n x k} :=
    Nat.rec (motive := fun n => {k : ℕ // Hit n x k})
      ⟨Nat.find (h0 x),Nat.find_spec (h0 x)⟩
      (fun n t => ⟨Nat.find (hex n x t.val t.property),(Nat.find_spec (hex n x t.val t.property)).1⟩) n
  let j (n : ℕ) (x : T) : ℕ := (pick x n).val
  have j0 (x : T) : j 0 x=Nat.find (h0 x) := rfl
  have js (n : ℕ) (x : T) : j (n+1) x=Nat.find (hex n x (j n x) (pick x n).property) := rfl
  have mj (n : ℕ) : Measurable (j n) := by
    induction n with
    | zero =>
      rw [show j 0 = (fun x=>Nat.find (h0 x)) from funext j0]
      exact measurable_find h0 (mh 0)
    | succ n hn =>
      rw [show j (n+1) = (fun x=>Nat.find (hex n x (j n x) (pick x n).property)) from funext (js n)]
      apply measurable_find
      intro k
      have mD : Measurable (fun x => dist (d k) (d (j n x))) :=
        measurable_const.dist ((measurable_of_countable d).comp hn)
      exact (mh (n+1) k).inter (measurableSet_lt mD measurable_const)
  have jieq {x y : T} (h : F x=F y) (n : ℕ) : j n x=j n y := by
    induction n with
    | zero =>
      rw [j0,j0]
      apply Nat.find_congr'
      intro k
      dsimp [Hit]
      rw [h]
    | succ n hn =>
      rw [js,js]
      apply Nat.find_congr'
      intro k
      change ((F x ∩ Metric.ball (d k) (r (n+1))).Nonempty ∧ dist (d k) (d (j n x)) < 2*r n) ↔
        ((F y ∩ Metric.ball (d k) (r (n+1))).Nonempty ∧ dist (d k) (d (j n y)) < 2*r n)
      rw [h,hn]
  let u (x : T) (n : ℕ) := d (j n x)
  have uc (x : T) : CauchySeq (u x) := by
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro n
    have e := (Nat.find_spec (hex n x (j n x) (pick x n).property)).2
    simpa only [u,js,dist_comm,r] using e.le
  let b (x : T) := limUnder atTop (u x)
  have hb (x : T) : Tendsto (u x) atTop (𝓝 (b x)) :=
    tendsto_nhds_limUnder ((cauchySeq_tendsto_of_complete (uc x)))
  refine ⟨b,measurable_of_tendsto_metrizable
    (fun n => (measurable_of_countable d).comp (mj n)) (tendsto_pi_nhds.2 hb),?_,?_⟩
  · intro x
    choose v hv vb using fun n => (pick x n).property
    have hV : Tendsto v atTop (𝓝 (b x)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      have limr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)
      have limU : Tendsto (fun n => dist (u x n) (b x)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (hb x)
      have hh : Tendsto (fun n=>r n + dist (u x n) (b x)) atTop (𝓝 0) := by
        simpa only [zero_add] using limr.add limU
      exact squeeze_zero (fun _=>dist_nonneg) (fun n=>
        (dist_triangle _ (u x n) _).trans (add_le_add_left (Metric.mem_ball.1 (vb n)).le _)) hh
    exact (cF x).mem_of_tendsto hV (Eventually.of_forall hv)
  · intro x y h
    change limUnder atTop (u x)=limUnder atTop (u y)
    congr 1
    funext n
    exact congrArg d (jieq h n)

#print axioms measurable_canonical_closed_choice
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.OddCorrection
noncomputable section
section BorelOrbit
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [TopologicalSpace X]
  [PolishSpace X] [BorelSpace X] [MulAction G X]
  (μ : Measure X) [IsFiniteMeasure μ]
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))

include mAct in
set_option maxHeartbeats 1800000 in
theorem conull_borel_stabilizer_hits :
    ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ=0 ∧
      (∀ x : X, IsClosed {g : G | g • x=x}) ∧
      ∀ U : Set G, IsOpen U →
        MeasurableSet {x : X | x∈C ∧ ({g : G | g • x=x} ∩ U).Nonempty} := by
  classical
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  have hclosed (x : X) : IsClosed {g : G | g • x=x} := by
    let : TopologicalSpace M.Space := M.topology
    let : PolishSpace M.Space := M.polish
    let : MeasurableSpace M.Space := borel M.Space
    let : MulAction G M.Space := M.action
    let : ContinuousSMul G M.Space := M.continuousAction
    have ce : {g : G | g • x=x} = {g : G | g • M.embed x=M.embed x} := by
      ext g
      change (g • x=x) ↔ g • M.embed x=M.embed x
      change (g • x=x) ↔ M.action.smul g (M.embed x)=M.embed x
      rw [← M.equivariant]
      exact M.embedding.injective.eq_iff.symm
    rw [ce]
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  obtain ⟨V,cV,_,bV⟩ := TopologicalSpace.exists_countable_basis G
  have oV (v : Set G) (hv : v∈V) : IsOpen v := bV.isOpen hv
  let B := {v : Set G // v∈V}
  let : Countable B := cV.to_subtype
  let A (U : Set G) := {x : X | ({g : G | g • x=x} ∩ U).Nonempty}
  have ha (U : Set G) (oU : IsOpen U) : AnalyticSet (A U) := by
    let D := {p : X×G | p.2∈U ∧ p.2 • p.1=p.1}
    have md : MeasurableSet D :=
      (measurable_snd oU.measurableSet).inter
        (measurableSet_eq_fun (mAct.comp (measurable_snd.prodMk measurable_fst)) measurable_fst)
    have he : Prod.fst '' D=A U := by
      ext x
      constructor
      · rintro ⟨⟨y,g⟩,⟨hu,hg⟩,rfl⟩
        exact ⟨g,hg,hu⟩
      · rintro ⟨g,hg,hu⟩
        exact ⟨(x,g),⟨hu,hg⟩,rfl⟩
    exact he ▸ md.analyticSet.image_of_continuous continuous_fst
  choose p q mp mq pSub qSup zero using fun v : B => analytic_borel_core μ (ha v.val (oV v.val v.property))
  let C := (⋃ v : B,q v \ p v)ᶜ
  have mC : MeasurableSet C := (MeasurableSet.iUnion (fun v : B=>(mq v).diff (mp v))).compl
  have c0 : μ Cᶜ=0 := by
    have eq : Cᶜ=⋃ v : B,q v \ p v := compl_compl _
    rw [eq]
    exact measure_iUnion_null zero
  have good (v : B) (x : X) (hx : x∈C) : x∈A v.val ↔ x∈p v := by
    refine ⟨fun h => ?_,fun h=>pSub v h⟩
    by_contra k
    exact hx (mem_iUnion.2 ⟨v,qSup v h,k⟩)
  refine ⟨C,mC,c0,hclosed,?_⟩
  intro U oU
  let I := {v : B // v.val⊆U}
  have me : {x : X | x∈C ∧ ({g : G | g • x=x} ∩ U).Nonempty}
      = C ∩ ⋃ v : I,p v.val := by
    ext x
    constructor
    · rintro ⟨hx,g,hg,hU⟩
      obtain ⟨v,hv,gv,vU⟩ := bV.mem_nhds_iff.1 (oU.mem_nhds hU)
      exact ⟨hx,mem_iUnion.2 ⟨⟨⟨v,hv⟩,vU⟩,(good ⟨v,hv⟩ x hx).1 ⟨g,hg,gv⟩⟩⟩
    · rintro ⟨hx,hv⟩
      obtain ⟨v,ex⟩ := mem_iUnion.1 hv
      obtain ⟨g,hg,gv⟩ := (good v.val x hx).2 ex
      exact ⟨hx,⟨g,hg,v.property gv⟩⟩
  rw [me]
  exact mC.inter (MeasurableSet.iUnion fun v : I=>mp v.val)

include mAct in
set_option maxHeartbeats 1800000 in
theorem conull_borel_orbit_agreement :
    ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ=0 ∧ ∃ E : Setoid X,
      MeasurableSet {z : X×X | E.r z.1 z.2} ∧
      ∀ x∈C, ∀ y∈C, E.r x y ↔ PhysicalOrbit (G:=G) x y := by
  classical
  obtain ⟨C,mC,c0,closed,h⟩ := conull_borel_stabilizer_hits μ mAct
  obtain ⟨V,cV,_,bV⟩ := TopologicalSpace.exists_countable_basis G
  have oV (v : Set G) (hv : v∈V) : IsOpen v := bV.isOpen hv
  let B := {v : Set G // v∈V}
  let : Countable B := cV.to_subtype
  let F (p : X×G) : Set G := if p.1∈C then p.2 • {k : G | k • p.1=p.1} else {p.2}
  have cf (p : X×G) : IsClosed (F p) := by
    by_cases e : p.1∈C
    · rw [show F p = _ from ite_eq_left e]
      exact (Homeomorph.mulLeft p.2).isClosedMap _ (closed p.1)
    · rw [show F p = _ from ite_eq_right e]
      exact isClosed_singleton
  have nf (p : X×G) : (F p).Nonempty := by
    by_cases e : p.1∈C
    · exact ⟨p.2,by simpa only [F,ite_eq_left e] using
        (show p.2 ∈ p.2 • {k : G | k • p.1=p.1} from
          ⟨1,one_smul _ _,mul_one _⟩)⟩
    · exact ⟨p.2,by simp [F,e]⟩
  have mf (U : Set G) (oU : IsOpen U) : MeasurableSet {p | (F p ∩ U).Nonempty} := by
    let V' := {v : B×B | v.1.val ×ˢ v.2.val ⊆ (fun p : G×G=>p.1*p.2)⁻¹' U}
    let L := ⋃ v : V', {x : X | x∈C ∧ ({k : G | k • x=x} ∩ v.val.2.val).Nonempty} ×ˢ v.val.1.val
    have mL : MeasurableSet L := MeasurableSet.iUnion fun v : V' =>
      (h _ (oV _ v.val.2.property)).prod ((oV _ v.val.1.property).measurableSet)
    have he : {p | (F p ∩ U).Nonempty}=L ∪ (Cᶜ ×ˢ U) := by
      ext p
      by_cases e : p.1∈C
      · constructor
        · rintro ⟨w,hw,wu⟩
          rw [show F p = _ from ite_eq_left e] at hw
          obtain ⟨k,ks,rfl⟩ := hw
          have nU := (oU.preimage (continuous_fst.mul continuous_snd)).mem_nhds
            (show (p.2,k)∈(fun z : G×G=>z.1*z.2)⁻¹' U from wu)
          rw [nhds_prod_eq] at nU
          obtain ⟨a,ha,b,hb,ab⟩ := mem_prod_iff.1 nU
          obtain ⟨a',va,ap,aa⟩ := bV.mem_nhds_iff.1 ha
          obtain ⟨b',vb,bp,bb⟩ := bV.mem_nhds_iff.1 hb
          have sub := (Set.prod_mono aa bb).trans ab
          exact Or.inl (mem_iUnion.2 ⟨⟨(⟨a',va⟩,⟨b',vb⟩),sub⟩,⟨e,k,ks,bp⟩,ap⟩)
        · rintro (hL|hn)
          · obtain ⟨v,hv,ha⟩ := mem_iUnion.1 hL
            obtain ⟨k,hk,hK⟩ := hv.2
            refine ⟨p.2*k,?_,?_⟩
            · simpa only [F,ite_eq_left e] using (show p.2*k∈p.2 • {g : G | g • p.1=p.1} from ⟨k,hk,rfl⟩)
            · exact (show (p.2,k)∈(fun z : G×G=>z.1*z.2)⁻¹' U from v.property ⟨ha,hK⟩)
          · exact (hn.1 e).elim
      · constructor
        · rintro ⟨w,hw,hu⟩
          rw [show F p = _ from ite_eq_right e] at hw
          exact Or.inr ⟨e,(mem_singleton_iff.1 hw) ▸ hu⟩
        · rintro (hL|hn)
          · obtain ⟨_,hv,_⟩ := mem_iUnion.1 hL
            exact (e hv.1).elim
          · exact ⟨p.2,by simp [F,e],hn.2⟩
    rw [he]
    exact mL.union (mC.compl.prod oU.measurableSet)
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  obtain ⟨c,mc,cc,ce⟩ := measurable_canonical_closed_choice F cf nf mf
  let T (p : X×G) : X×X := (p.1,p.2 • p.1)
  let D := {p : X×G | p.1∈C ∧ c p=p.2}
  have mD : MeasurableSet D :=
    (measurable_fst mC).inter (measurableSet_eq_fun mc measurable_snd)
  have mT : Measurable T := measurable_fst.prodMk (mAct.comp (measurable_snd.prodMk measurable_fst))
  have key {x : X} (hx : x∈C) (v a : G) :
      v ∈ F (x,a) ↔ v • x=a • x := by
    change v∈ (if x∈C then a • {k : G | k • x=x} else {a}) ↔ _
    rw [ite_eq_left hx,mem_smul_set_iff_inv_smul_mem]
    change (a⁻¹ * v) • x=x ↔ v • x=a • x
    rw [mul_smul]
    constructor
    · intro h0
      simpa only [smul_inv_smul] using congrArg (fun w : X=>a • w) h0
    · intro h0
      rw [h0,inv_smul_smul]
  have hi : Injective (fun p : D=>T p.val) := by
    rintro ⟨⟨x,g⟩,hx,hg⟩ ⟨⟨y,k⟩,_,hk⟩ hh
    have ex : x=y := congrArg Prod.fst hh
    subst y
    have ek : g • x=k • x := congrArg Prod.snd hh
    have ee : F (x,g)=F (x,k) := by
      ext v
      rw [key hx,key hx,ek]
    exact Subtype.ext (Prod.ext rfl (hg.symm.trans ((ce _ _ ee).trans hk)))
  let : StandardBorelSpace D := mD.standardBorel
  have mR : MeasurableSet (range (fun p : D=>T p.val)) :=
    ((mT.comp measurable_subtype_coe).measurableEmbedding hi).measurableSet_range
  have hr (x y : X) : (x,y)∈range (fun p : D=>T p.val) ↔ x∈C ∧ PhysicalOrbit (G:=G) x y := by
    constructor
    · rintro ⟨⟨⟨x',g⟩,hx',_⟩,hh⟩
      have h1 : x'=x := congrArg Prod.fst hh
      have h2 : g • x'=y := congrArg Prod.snd hh
      subst x'
      exact ⟨hx',g,h2.symm⟩
    · rintro ⟨hx,g,rfl⟩
      let a := c (x,g)
      have ea : a • x=g • x := (key hx _ _).1 (cc (x,g))
      have ee : F (x,a)=F (x,g) := by ext k; rw [key hx,key hx,ea]
      exact ⟨⟨(x,a),hx,ce _ _ ee⟩,Prod.ext rfl ea⟩
  let E : Setoid X :=
    { r := fun x y=> (x∈C ∧ y∈C ∧ PhysicalOrbit (G:=G) x y) ∨ x=y
      iseqv := ⟨fun _ => Or.inr rfl,?_,?_⟩ }
  · exact ⟨C,mC,c0,E,by
        have eq : {p : X×X | E.r p.1 p.2} =
            ((range (fun p : D=>T p.val)) ∩ Prod.snd ⁻¹' C) ∪ {p : X×X | p.1=p.2} := by
          ext ⟨x,y⟩
          change ((x∈C ∧ y∈C ∧ PhysicalOrbit (G:=G) x y) ∨ x=y) ↔
            (((x,y)∈range (fun p : D=>T p.val)) ∧ y∈C) ∨ x=y
          rw [hr]
          tauto
        rw [eq]
        exact (mR.inter (measurable_snd mC)).union (measurableSet_eq_fun measurable_fst measurable_snd),
      fun x hx y hy => ⟨fun h => h.elim (fun h=>h.2.2) (fun h=>h ▸ ⟨1,(one_smul _ _).symm⟩),
        fun o=>Or.inl ⟨hx,hy,o⟩⟩⟩
  · rintro x y (⟨hx,hy,o⟩|e)
    · exact Or.inl ⟨hy,hx,physicalOrbit_symm o⟩
    · exact Or.inr e.symm
  · rintro x y z (⟨hx,hy,o⟩|rfl) hO
    · rcases hO with ⟨_,hz,o'⟩|rfl
      · exact Or.inl ⟨hx,hz,physicalOrbit_trans o o'⟩
      · exact Or.inl ⟨hx,hy,o⟩
    · exact hO

end BorelOrbit
#print axioms conull_borel_orbit_agreement
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsUniversality.Transport.OddCorrection
noncomputable section

def physicalOrbitSetoid (G X : Type*) [Group G] [MulAction G X] : Setoid X where
  r := PhysicalOrbit (G:=G)
  iseqv := ⟨physicalOrbit_refl,fun h=>physicalOrbit_symm h,fun h k=>physicalOrbit_trans h k⟩

section FullInclusion
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] [MulAction G X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))
  (pres : ∀ g : G, MeasurePreserving (fun x : X=>g • x) μ μ)
local notation "HX" => physicalOrbitFullSubgroup (μ:=μ) (ν:=μ)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl mAct

def conullSquareInclusion (E : Setoid X) : Prop :=
  ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ=0 ∧
    ∀ x∈C,∀ y∈C,PhysicalOrbit (G:=G) x y → E.r x y

def fullGroupWithin (E : Setoid X) : Prop :=
  ∀ a : HX, ∀ᵐ x ∂μ,E.r x (a.val.forward x)

def involutionsWithin (E : Setoid X) : Prop :=
  ∀ a : HX, a*a=1 → ∀ᵐ x ∂μ,E.r x (a.val.forward x)

theorem conullSquareInclusion_implies_fullGroupWithin (E : Setoid X) :
    conullSquareInclusion (G:=G) μ E → fullGroupWithin μ mAct E := by
  rintro ⟨C,_,hC,h⟩ a
  have h0 : ∀ᵐ x ∂μ,x∈C := by rwa [ae_iff]
  filter_upwards [h0,(forwardPreserves μ a.val).quasiMeasurePreserving.ae h0,
    (orbitFull_membership_iff mAct a.val).1 a.property] with x hx hx' ho
  exact h x hx (a.val.forward x) hx' (ho.imp fun _ hh=>hh.symm)

include pres in
theorem printed_reconstruction_for_borel_equivalence
    (E : Setoid X) (mE : MeasurableSet {z : X×X | E.r z.1 z.2}) :
    (fullGroupWithin μ mAct E ↔ conullSquareInclusion (G:=G) μ E) ∧
    (involutionsWithin μ mAct E ↔ conullSquareInclusion (G:=G) μ E) := by
  have impl : involutionsWithin μ mAct E → conullSquareInclusion (G:=G) μ E := by
    intro h
    apply (borel_target_square_iff_actual_involution_tests μ mAct pres E mE).2
    intro t ht it ot
    have hSq : t∘t=ᵐ[μ]id := Eventually.of_forall it
    obtain ⟨a,aF,aR⟩ := auto_from_joint_physical_maps (μ:=μ) (ν:=μ)
      Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl t t
      ht.measurable ht.measurable ht.map_eq ht.map_eq (hSq.mono fun _ h0=>⟨h0,h0⟩)
    have orb : ∀ᵐ x ∂μ,∃ g : G,g • x=a.forward x := by
      filter_upwards [aF] with x hx
      obtain ⟨g,og⟩ := ot x
      exact ⟨g,og.symm.trans hx.symm⟩
    let q : HX := ⟨a,(orbitFull_membership_iff mAct a).2 orb⟩
    let := PhysicalAEAuto.group (μ:=μ) (ν:=μ)
      Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
    have aeq : a.inverse=a.forward := AEEqFun.ext (aR.trans aF.symm)
    have qi : q⁻¹=q := Subtype.ext (physical_forward_ext μ _ _ (by
      change ((a⁻¹).forward:X→X)=ᵐ[μ]a.forward
      rw [physical_forward_inv μ a,aeq]))
    have hq : q*q=1 := (congrArg (fun w : HX=>w*q) qi.symm).trans (inv_mul_cancel q)
    filter_upwards [aF,h q hq] with x hx he
    exact hx ▸ he
  have impl' (h : fullGroupWithin μ mAct E) : involutionsWithin μ mAct E := fun a _=>h a
  exact ⟨⟨fun h=>impl (impl' h),conullSquareInclusion_implies_fullGroupWithin μ mAct E⟩,
    ⟨impl,fun h=>impl' (conullSquareInclusion_implies_fullGroupWithin μ mAct E h)⟩⟩

variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [PolishSpace J]
  [MeasurableSpace J] [BorelSpace J] [MulAction J X]
  (nAct : Measurable (fun p : J×X=>p.1 • p.2))
local notation "HY" => physicalOrbitFullSubgroup (μ:=μ) (ν:=μ)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl nAct

include pres in
theorem printed_reconstruction_for_two_spatial_orbit_relations :
    let E := physicalOrbitSetoid J X
    ((∀ a : HX,a.val∈HY) ↔ conullSquareInclusion (G:=G) μ E) ∧
    ((∀ a : HX,a*a=1 → a.val∈HY) ↔ conullSquareInclusion (G:=G) μ E) := by
  intro E
  obtain ⟨C,mC,c0,R,mR,hr⟩ := conull_borel_orbit_agreement μ nAct
  have hFull : ∀ a : HX, a.val∈HY ↔ ∀ᵐ x ∂μ,R.r x (a.val.forward x) := by
    intro a
    change (∃ v : X→ₘ[μ]J, aeActionImage nAct v=a.val.forward) ↔ _
    rw [orbitFull_membership_iff nAct a.val]
    have hC : ∀ᵐ x ∂μ,x∈C := by rwa [ae_iff]
    have ee : ∀ᵐ x ∂μ,(∃ g : J,g • x=a.val.forward x) ↔ R.r x (a.val.forward x) := by
      filter_upwards [hC,(forwardPreserves μ a.val).quasiMeasurePreserving.ae hC] with x hx hy
      exact (show (∃ g : J,g • x=a.val.forward x) ↔ PhysicalOrbit (G:=J) x (a.val.forward x)
        from ⟨fun h=>h.imp fun _ e=>e.symm,fun h=>h.imp fun _ e=>e.symm⟩).trans
        (hr x hx _ hy).symm
    exact ⟨fun h=>h.congr ee,fun h=>h.congr (ee.mono fun _ h0=>h0.symm)⟩
  have hs : conullSquareInclusion (G:=G) μ R ↔ conullSquareInclusion (G:=G) μ E := by
    constructor <;> rintro ⟨D,mD,d0,hD⟩ <;>
      refine ⟨D∩C,mD.inter mC,by rw [compl_inter]; exact measure_union_null d0 c0,?_⟩
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ ho
      exact (hr x hx' y hy').1 (hD x hx y hy ho)
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ ho
      exact (hr x hx' y hy').2 (hD x hx y hy ho)
  obtain ⟨hG,hI⟩ := printed_reconstruction_for_borel_equivalence μ mAct pres R mR
  exact ⟨(forall_congr' hFull).trans (hG.trans hs),
    (forall_congr' fun a=>imp_congr_right fun _=>hFull a).trans (hI.trans hs)⟩

end FullInclusion
#print axioms printed_reconstruction_for_borel_equivalence
#print axioms printed_reconstruction_for_two_spatial_orbit_relations
end
end InvariantsUniversality.Transport.Reconstruct

public section
open Function MeasureTheory Filter Set Topology MeasurableSpace
open scoped ENNReal Pointwise Topology
namespace InvariantsUniversality.Transport.Reconstruct
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsUniversality.Transport.OddCorrection
noncomputable section
section FullPrintedIso
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] [MulAction G X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))
  (pres : ∀ g : G, MeasurePreserving (fun x : X=>g • x) μ μ)
local notation "HX" => physicalOrbitFullSubgroup (μ:=μ) (ν:=μ)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl mAct
variable {J Y : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [PolishSpace J]
  [MeasurableSpace J] [BorelSpace J] [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y]
  [BorelSpace Y] [MulAction J Y]
  (ν : Measure Y) [IsProbabilityMeasure ν]
  (nAct : Measurable (fun p : J×Y=>p.1 • p.2))
  (nPres : ∀ g : J, MeasurePreserving (fun y : Y=>g • y) ν ν)
local notation "HY" => physicalOrbitFullSubgroup (μ:=ν) (ν:=ν)
  Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl nAct

include pres nAct in
theorem pmp_mapping_orbitwise_on_all_automorphisms_gives_conull_forward_relation
    (f : X→Y) (hf : MeasurePreserving f μ ν)
    (ht : ∀ a : HX, ∀ᵐ x ∂μ,PhysicalOrbit (G:=J) (f x) (f (a.val.forward x))) :
    ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ=0 ∧
      ∀ x∈C,∀ y∈C,PhysicalOrbit (G:=G) x y → PhysicalOrbit (G:=J) (f x) (f y) := by
  obtain ⟨B,mB,b0,R,mR,hR⟩ := conull_borel_orbit_agreement ν nAct
  let E := Setoid.comap f R
  have mE : MeasurableSet {z : X×X | E.r z.1 z.2} :=
    (hf.measurable.prodMap hf.measurable) mR
  have bc : ∀ᵐ y ∂ν,y∈B := by rwa [ae_iff]
  have hc : ∀ᵐ x ∂μ,f x∈B := hf.quasiMeasurePreserving.ae bc
  have hall : fullGroupWithin μ mAct E := by
    intro a
    filter_upwards [hc,(forwardPreserves μ a.val).quasiMeasurePreserving.ae hc,ht a] with x hx hx' h
    exact (hR _ hx _ hx').2 h
  obtain ⟨C,mC,c0,hC⟩ := ((printed_reconstruction_for_borel_equivalence μ mAct pres E mE).1).1 hall
  refine ⟨C∩f⁻¹' B,mC.inter (hf.measurable mB),?_,?_⟩
  · rw [compl_inter]
    exact measure_union_null c0 (ae_iff.1 hc)
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ o
    exact (hR _ hx' _ hy').1 (hC x hx y hy o)

include pres nPres in
/-- Literal ergodic atomless clause of Corollary 14.6.3: the original
abstract full-group isomorphism is implemented by a genuine
measure-preserving orbit equivalence on conull Borel domains. -/
theorem printed_reconstruction_every_abstract_iso
    (atX : ∀ x : X,μ {x}=0) (atY : ∀ y : Y,ν {y}=0)
    (ergX : ∀ S : Set X, MeasurableSet S →
      (∀ g : G,g • S=ᵐ[μ]S) → (μ S=0 ∨ μ Sᶜ=0))
    (ergY : ∀ S : Set Y, MeasurableSet S →
      (∀ g : J,g • S=ᵐ[ν]S) → (ν S=0 ∨ ν Sᶜ=0))
    (e : HX≃*HY) :
    ∃ f : X→Y, ∃ g : Y→X, MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
      (∀ a : HX, f∘a.val.forward=ᵐ[μ](e a).val.forward∘f) ∧
      (∀ b : HY, g∘b.val.forward=ᵐ[ν](e.symm b).val.forward∘g) ∧
      ∃ C : Set X, ∃ D : Set Y, MeasurableSet C ∧ MeasurableSet D ∧ μ Cᶜ=0 ∧ ν Dᶜ=0 ∧
        MapsTo f C D ∧ MapsTo g D C ∧ LeftInvOn g f C ∧ LeftInvOn f g D ∧
        ∀ x∈C,∀ x'∈C, PhysicalOrbit (G:=G) x x' ↔ PhysicalOrbit (G:=J) (f x) (f x') := by
  obtain ⟨f,g,hf,hg,fg,gf,fcon,gcon⟩ := original_abstract_fullGroup_iso_is_spatial_pmp
    μ mAct pres ν nAct nPres atX atY ergX ergY e
  have ft (a : HX) : ∀ᵐ x ∂μ,PhysicalOrbit (G:=J) (f x) (f (a.val.forward x)) := by
    have ht := (orbitFull_membership_iff nAct (e a).val).1 (e a).property
    filter_upwards [hf.quasiMeasurePreserving.ae ht,fcon a] with x hx hh
    exact hx.imp (fun _ ee => hh.trans ee.symm)
  have gt (b : HY) : ∀ᵐ y ∂ν,PhysicalOrbit (G:=G) (g y) (g (b.val.forward y)) := by
    have ht := (orbitFull_membership_iff mAct (e.symm b).val).1 (e.symm b).property
    filter_upwards [hg.quasiMeasurePreserving.ae ht,gcon b] with y hy hh
    exact hy.imp (fun _ ee => hh.trans ee.symm)
  obtain ⟨A,mA,a0,fa⟩ := pmp_mapping_orbitwise_on_all_automorphisms_gives_conull_forward_relation
    μ mAct pres ν nAct f hf ft
  obtain ⟨B,mB,b0,gb⟩ := pmp_mapping_orbitwise_on_all_automorphisms_gives_conull_forward_relation
    ν nAct nPres μ mAct g hg gt
  let C := A∩f⁻¹' B ∩ {x | g (f x)=x}
  let D := B∩g⁻¹' A ∩ {y | f (g y)=y}
  have ma : ∀ᵐ x ∂μ,x∈A := by rwa [ae_iff]
  have mb : ∀ᵐ y ∂ν,y∈B := by rwa [ae_iff]
  have mc : MeasurableSet C := (mA.inter (hf.measurable mB)).inter
    (measurableSet_eq_fun (hg.measurable.comp hf.measurable) measurable_id)
  have md : MeasurableSet D := (mB.inter (hg.measurable mA)).inter
    (measurableSet_eq_fun (hf.measurable.comp hg.measurable) measurable_id)
  have cc : ∀ᵐ x ∂μ,x∈C := by
    filter_upwards [ma,hf.quasiMeasurePreserving.ae mb,fg] with x hx hy hr
    exact ⟨⟨hx,hy⟩,hr⟩
  have dd : ∀ᵐ y ∂ν,y∈D := by
    filter_upwards [mb,hg.quasiMeasurePreserving.ae ma,gf] with y hy hx hr
    exact ⟨⟨hy,hx⟩,hr⟩
  refine ⟨f,g,hf,hg,fcon,gcon,C,D,mc,md,ae_iff.1 cc,ae_iff.1 dd,?_,?_,?_,?_,?_⟩
  · rintro x ⟨⟨hx,hy⟩,he⟩
    have hh : g (f x)=x := he
    exact ⟨⟨hy,show g (f x)∈A by rwa [hh]⟩,congrArg f hh⟩
  · rintro y ⟨⟨hy,hx⟩,he⟩
    have hh : f (g y)=y := he
    exact ⟨⟨hx,show f (g y)∈B by rwa [hh]⟩,congrArg g hh⟩
  · exact fun _ hx=>hx.2
  · exact fun _ hy=>hy.2
  · rintro x ⟨⟨hx,hy⟩,he⟩ x' ⟨⟨hx',hy'⟩,he'⟩
    refine ⟨fa x hx x' hx',fun ho=>?_⟩
    have e0 : g (f x)=x := he
    have e1 : g (f x')=x' := he'
    simpa only [e0,e1] using gb (f x) hy (f x') hy' ho

end FullPrintedIso
#print axioms printed_reconstruction_every_abstract_iso
end
end InvariantsUniversality.Transport.Reconstruct
