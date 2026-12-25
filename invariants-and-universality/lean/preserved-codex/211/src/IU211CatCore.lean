import IU211Mix
import TauKU

/-! Category part of Least-Supports.tex §2.1.1. -/
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.RowPermutation
noncomputable section
namespace InvariantsUniversality.RowCore

private theorem cat_hit {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {P : X → Prop} (h : ∀ᵇ x, P x) {U : Set X} (o : IsOpen U) (u : U.Nonempty) :
    ∃ x ∈ U, P x :=
  (dense_of_mem_residual (s := {x | P x}) h).inter_open_nonempty _ o u

/-- A countable range on a residual set gives local constancy modulo meagre sets. -/
private theorem cat_local {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → C} (m : Measurable k) {a : Set C} (c : a.Countable) (h : ∀ᵇ x, k x ∈ a) :
    ∀ᵇ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᵇ y, y ∈ U → k y = k x := by
  choose U o e using fun y : C => (m (measurableSet_singleton y)).residualEq_isOpen
  filter_upwards [h, (eventually_countable_ball c).mpr (fun y _ => (e y).mem_iff)] with x hx he
  refine ⟨U (k x),o _,(he _ hx).mp rfl,?_⟩
  filter_upwards [(e (k x)).mem_iff] with y hy
  exact hy.mpr

/-- Every nonempty open neighbourhood in the acting space has dense image
in some finite-head section, for a typical starting array. -/
def CatOrbit {H : Type*} [TopologicalSpace H] (a : H → Ω → Ω) :=
  ∀ᵇ x, ∀ g : H, ∀ U : Set H, IsOpen U → g ∈ U →
    ∃ F : Window, ∀ (y : Ω) (V : Set Ω), IsOpen V → mix F (a g x) y ∈ V →
      ∃ h ∈ U, a h x ∈ V

/-- The predicate asserts agreement of every bit whenever its open representative
meets a section. It is Borel because projection of an open set is open. -/
private def Frozen (f : Ω → C) (V : ℕ → Bool → Set Ω) (x : Ω) :=
  ∃ F : Window, ∀ j b, (∃ y, mix F x y ∈ V j b) → f x j = b

private theorem cat_frozen {f : Ω → C} (mf : Measurable f) {V : ℕ → Bool → Set Ω}
    (o : ∀ j b, IsOpen (V j b)) : MeasurableSet {x | Frozen f V x} := by
  simp only [Frozen, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun F => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun b => MeasurableSet.imp ?_ ((mf.eval (a := j)) (measurableSet_singleton b))
  have e : {x | ∃ y, mix F x y ∈ V j b} =
      Prod.fst '' ((fun p : Ω × Ω => mix F p.1 p.2) ⁻¹' V j b) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩; exact ⟨(x,y),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩; exact ⟨y,hy⟩
  rw [e]
  exact (isOpenMap_fst _ ((o j b).preimage (mix_cont F))).measurableSet

/-- Transport typical pairs through the action. An open representative for each
output bit gives a single set of relative continuity, valid on typical sections. -/
theorem cat_capture {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [BaireSpace H] [Nonempty H]
    {a : H → Ω → Ω} (orb : CatOrbit a) (w : Ω × H ≃ₜ Ω × H)
    (e : ∀ x g, (w (x,g)).1 = a g x)
    {f : Ω → C} (mf : Measurable f) {A : Ω → Set C} (ca : ∀ x, (A x).Countable)
    (inv : ∀ g x, A (a g x) = A x) (mem : ∀ᵇ x, f x ∈ A x) :
    ∀ᵇ x, ∃ F : Window, ∀ᵇ y, f (mix F x y) = f x := by
  have along {P : Ω → Prop} (p : ∀ᵇ x, P x) : ∀ᵇ x, ∀ᵇ g, P (a g x) := by
    simp_rw [← e]
    exact TauCeti.curry_le_residual
      (tendsto_residual_of_isOpenMap w.continuous w.isOpenMap
        (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst p))
  choose V o ev using fun (j : ℕ) (b : Bool) =>
    ((mf.eval (a := j)) (measurableSet_singleton b)).residualEq_isOpen
  have good : ∀ᵇ x, ∀ j b, f x j = b ↔ x ∈ V j b :=
    eventually_countable_forall.mpr fun j =>
      eventually_countable_forall.mpr fun b => (ev j b).mem_iff
  have frozen : ∀ᵇ x, Frozen f V x := by
    have m := ((cat_frozen mf o).preimage w.continuous.fst.measurable).baireMeasurableSet
    have t : (fun p => (w p).1) ⁻¹' {x | Frozen f V x} ∈ residual (Ω × H) := by
      apply m.eventually_eventually_left_iff_mem_residual.mp
      filter_upwards [orb,along mem,along good] with x hx mx gx
      have ct : Continuous (fun g => a g x) := by
        simp_rw [← e]
        exact w.continuous.fst.comp (continuous_const.prodMk continuous_id)
      have mx' : ∀ᵇ g, f (a g x) ∈ A x := by
        filter_upwards [mx] with g hg
        rw [inv] at hg
        exact hg
      filter_upwards [cat_local (mf.comp ct.measurable) (ca x) mx'] with g ⟨U,uo,gu,hu⟩
      change Frozen f V (w (x,g)).1
      rw [e]
      obtain ⟨F,hF⟩ := hx g U uo gu
      refine ⟨F, fun j b ⟨y,hy⟩ => ?_⟩
      obtain ⟨h,hh,hv⟩ := hF y _ (o j b) hy
      obtain ⟨k,⟨ku,kv⟩,kk,kg⟩ := cat_hit (hu.and gx)
        (uo.inter ((o j b).preimage ct)) ⟨h,hh,hv⟩
      exact (congrFun (kk ku) j).symm.trans ((kg j b).mpr kv)
    have u : Prod.fst ⁻¹' {x | Frozen f V x} ∈ residual (Ω × H) := by
      rw [← w.residual_map_eq]
      exact t
    obtain ⟨_,_,h⟩ := cat_hit (TauCeti.eventually_eventually_right_of_mem_residual u)
      isOpen_univ univ_nonempty
    exact h
  have sec : ∀ᵇ x, ∀ F : Window, ∀ᵇ y, ∀ j b, f (mix F x y) j = b ↔ mix F x y ∈ V j b :=
    eventually_countable_forall.mpr fun F => mix_res F good
  filter_upwards [frozen,sec] with x ⟨F,hF⟩ hx
  refine ⟨F,?_⟩
  filter_upwards [hx F] with y hy
  exact funext fun j => (hF j _ ⟨y,(hy j _).mp rfl⟩).symm

/-- A typical orbit meeting every open set compatible with the fixed rows
forces zero–one even for invariance modulo meagre exceptions per transformation. -/
theorem cat_zero {S : Set ℕ} {B : Set Ω} (m : MeasurableSet B)
    (dep : DependsOn (fun x => x ∈ B) Sᶜ)
    (orb : ∀ᵇ x, ∀ (y : Ω) (V : Set Ω), IsOpen V → mix S x y ∈ V →
      ∃ h : Ω ≃ₜ Ω, (∀ᵇ z, h z ∈ B ↔ z ∈ B) ∧ h x ∈ V) :
    B ∈ residual Ω ∨ Bᶜ ∈ residual Ω := by
  obtain ⟨U,uo,eu⟩ := m.residualEq_isOpen
  obtain ⟨V,vo,ev⟩ := m.compl.residualEq_isOpen
  rcases U.eq_empty_or_nonempty with rfl|nu
  · right
    filter_upwards [eu.mem_iff] with x hx
    exact fun h => hx.mp h
  rcases V.eq_empty_or_nonempty with rfl|nv
  · left
    filter_upwards [ev.mem_iff] with x hx
    exact not_not.mp fun h => hx.mp h
  obtain ⟨x,xu,hx⟩ := cat_hit orb uo nu
  obtain ⟨y,yv⟩ := nv
  have cont : Continuous (fun z => mix Sᶜ z y) :=
    (mix_cont Sᶜ).comp (continuous_id.prodMk continuous_const)
  have yy : mix Sᶜ (mix S x y) y = y := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix,hi]
  obtain ⟨h,inv,hv⟩ := hx y _ (vo.preimage cont) (show mix Sᶜ (mix S x y) y ∈ V by rwa [yy])
  have q := (tendsto_residual_of_isOpenMap h.continuous h.isOpenMap).eventually
    (mix_res Sᶜ ev.mem_iff)
  obtain ⟨z,⟨zu,zv⟩,⟨bz,iz⟩,hz⟩ := cat_hit ((eu.mem_iff.and inv).and q)
    (uo.inter (vo.preimage (cont.comp h.continuous))) ⟨x,xu,hv⟩
  have bz' := iz.mpr (bz.mpr zu)
  obtain ⟨t,tv,ht⟩ := cat_hit hz
    (vo.preimage ((mix_cont Sᶜ).comp (continuous_const.prodMk continuous_id))) ⟨y,zv⟩
  have eq : (h z ∈ B) = (mix Sᶜ (h z) t ∈ B) := dep fun i hi => by simp [mix,hi]
  exact False.elim ((ht.mpr tv) (eq.mp bz'))

end InvariantsUniversality.RowCore
