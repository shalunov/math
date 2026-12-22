module

public import CubeTrace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.AnchorLookup

open JPCube (Cantor flipHomeomorph)
open CubeTrace (E0 e0_iff_eventual)

theorem e0_flip (S : Finset ℕ) (x : Cantor) : E0 x (JPCube.flip S x) := by
  exact S.finite_toSet.subset (fun i hi => by
    by_contra hn
    change i ∉ S at hn
    exact hi (by simp [JPCube.flip,hn]))

private theorem exists_flip_into {U : Set Cantor} (hU : IsOpen U) (hne : U.Nonempty)
    (x : Cantor) : ∃ S : Finset ℕ, JPCube.flip S x ∈ U := by
  classical
  obtain ⟨y, hy⟩ := hne
  obtain ⟨n,_,hn⟩ := JPCube.exists_prefix hU hy 0
  let S := (Finset.range n).filter (fun i => x i ≠ y i)
  refine ⟨S, hn (PiNat.mem_cylinder_iff.mpr ?_)⟩
  intro i hi
  have hi' : i ∈ Finset.range n := Finset.mem_range.mpr hi
  unfold JPCube.flip
  by_cases h : x i = y i
  · simp [S,h]
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi',h⟩
    simp only [hiS,ite_true]
    cases hx : x i <;> cases hy' : y i <;> simp_all

/-- A Borel set invariant on a comeager domain under eventual equality is
meager or comeager. The comeager domain is not required to be invariant. -/
theorem e0_zero_one_on_residual {C D : Set Cantor}
    (hC : C ∈ residual Cantor) (hD : MeasurableSet D)
    (hinv : ∀ x ∈ C, ∀ y ∈ C, E0 x y → (x ∈ D ↔ y ∈ D)) :
    IsMeagre D ∨ D ∈ residual Cantor := by
  classical
  by_cases hm : IsMeagre D
  · exact Or.inl hm
  · right
    obtain ⟨U,hU,hDU⟩ := hD.residualEq_isOpen
    have hDU' := eventuallyEqSet_iff.mp hDU
    have hne : U.Nonempty := by
      by_contra hn
      apply hm
      dsimp [IsMeagre]
      filter_upwards [hDU'] with y hy
      exact fun hd => hn ⟨y,hy.mp hd⟩
    have hbad : IsMeagre (U \ D) := by
      dsimp [IsMeagre]
      filter_upwards [hDU'] with y hy
      exact fun hb => hb.2 (hy.mpr hb.1)
    have hC' : IsMeagre Cᶜ := by simpa [IsMeagre] using hC
    have hShiftC (S : Finset ℕ) : ∀ᶠ x in residual Cantor, JPCube.flip S x ∈ C := by
      have h := hC'.preimage_of_isOpenMap (flipHomeomorph S).continuous (flipHomeomorph S).isOpenMap
      change ((flipHomeomorph S : Cantor → Cantor) ⁻¹' C) ∈ residual Cantor
      simpa only [IsMeagre, ← preimage_compl, compl_compl] using h
    have hShiftBad (S : Finset ℕ) : ∀ᶠ x in residual Cantor, JPCube.flip S x ∉ U \ D := by
      have h := hbad.preimage_of_isOpenMap (flipHomeomorph S).continuous (flipHomeomorph S).isOpenMap
      exact h
    filter_upwards [hC, eventually_countable_forall.mpr hShiftC,
      eventually_countable_forall.mpr hShiftBad] with x hx hxc hxb
    obtain ⟨S,hS⟩ := exists_flip_into hU hne x
    apply (hinv x hx (JPCube.flip S x) (hxc S) (e0_flip S x)).mpr
    by_contra hn
    exact hxb S ⟨hS,hn⟩

/-- Borel maps into countably separated spaces that are invariant on a
comeager domain are generically constant on that domain. -/
theorem e0_generically_constant_on_residual
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {C : Set Cantor} (hCB : MeasurableSet C) (hC : C ∈ residual Cantor)
    {f : C → Y} (hf : Measurable f)
    (hinv : ∀ x y : C, E0 x.val y.val → f x = f y) :
    ∃ y : Y, {x : Cantor | ∃ hx : x ∈ C, f ⟨x,hx⟩ = y} ∈ residual Cantor := by
  classical
  obtain ⟨g,hg,hgi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let bit (n : ℕ) : Set Cantor := Subtype.val '' {x : C | g (f x) n = true}
  have hbit (n : ℕ) : MeasurableSet (bit n) :=
    (MeasurableEmbedding.subtype_coe hCB).measurableSet_image'
      (((measurable_pi_apply n).comp (hg.comp hf)) (measurableSet_singleton true))
  have hiff (n : ℕ) {x : Cantor} (hx : x ∈ C) :
      x ∈ bit n ↔ g (f ⟨x,hx⟩) n = true := by
    constructor
    · rintro ⟨y,hy,he⟩
      have hm : y = ⟨x,hx⟩ := Subtype.ext he
      rwa [← hm]
    · intro h
      exact ⟨⟨x,hx⟩,h,rfl⟩
  have hzero (n : ℕ) : IsMeagre (bit n) ∨ bit n ∈ residual Cantor :=
    e0_zero_one_on_residual hC (hbit n) (by
      intro x hx y hy h
      rw [hiff n hx,hiff n hy,hinv ⟨x,hx⟩ ⟨y,hy⟩ h])
  let v : Cantor := fun n => if bit n ∈ residual Cantor then true else false
  have hv (n : ℕ) : ∀ᶠ x : Cantor in residual Cantor,
      ∀ hx : x ∈ C, g (f ⟨x,hx⟩) n = v n := by
    by_cases ho : bit n ∈ residual Cantor
    · filter_upwards [ho] with x hx h
      simpa [v,ho] using (hiff n h).mp hx
    · have hm : IsMeagre (bit n) := (hzero n).resolve_right ho
      filter_upwards [hm] with x hx h
      have hn : ¬ g (f ⟨x,h⟩) n = true := fun he => hx ((hiff n h).mpr he)
      simpa [v,ho] using hn
  have hv' : ∀ᶠ x : Cantor in residual Cantor,
      ∃ hx : x ∈ C, g (f ⟨x,hx⟩) = v := by
    filter_upwards [hC,eventually_countable_forall.mpr hv] with x hx hb
    exact ⟨hx,funext fun n => hb n hx⟩
  obtain ⟨x,hx,hv0⟩ := (dense_of_mem_residual hv').nonempty
  refine ⟨f ⟨x,hx⟩, ?_⟩
  filter_upwards [hv'] with z hz
  obtain ⟨hz,hzv⟩ := hz
  exact ⟨hz,hgi (hzv.trans hv0.symm)⟩

theorem e0_class_meagre (x : Cantor) : IsMeagre {y | E0 x y} := by
  classical
  have hsingle (a : Cantor) : IsMeagre ({a} : Set Cantor) := by
    apply IsNowhereDense.isMeagre
    change interior (closure ({a} : Set Cantor)) = ∅
    rw [isClosed_singleton.closure_eq]
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨z,hz⟩
    obtain ⟨n,_,hn⟩ := JPCube.exists_prefix isOpen_interior hz 0
    have hw : JPCube.flip {n} z ∈ PiNat.cylinder z n := by
      apply PiNat.mem_cylinder_iff.mpr
      intro i hi
      simp [JPCube.flip,ne_of_lt hi]
    have h1 : z = a := Set.mem_singleton_iff.mp (interior_subset hz)
    have h2 : JPCube.flip {n} z = a := Set.mem_singleton_iff.mp (interior_subset (hn hw))
    have he := congrFun (h2.trans h1.symm) n
    cases hz' : z n <;> simp [JPCube.flip,hz'] at he
  have hrep : {y | E0 x y} = ⋃ S : Finset ℕ, ({JPCube.flip S x} : Set Cantor) := by
    ext y
    constructor
    · intro he
      change E0 x y at he
      let S := he.toFinset
      apply mem_iUnion.mpr
      refine ⟨S,Set.mem_singleton_iff.mpr (funext fun i => ?_)⟩
      have hm : i ∈ S ↔ x i ≠ y i :=
        he.mem_toFinset
      by_cases h : x i = y i
      · simp [JPCube.flip,hm,h]
      · have hi : i ∈ S := hm.mpr h
        simp only [JPCube.flip,hi,ite_true]
        cases hx : x i <;> cases hy : y i <;> simp_all
    · intro hy
      obtain ⟨S,hS⟩ := mem_iUnion.mp hy
      rw [Set.mem_singleton_iff.mp hS]
      exact e0_flip S x
  rw [hrep]
  exact isMeagre_iUnion (fun S => hsingle (JPCube.flip S x))

/-- A comeager Borel restriction of eventual equality cannot be made smooth,
even into an arbitrary countably separated measurable target. -/
theorem e0_nonsmooth_on_residual
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {C : Set Cantor} (hCB : MeasurableSet C) (hC : C ∈ residual Cantor)
    (f : C → Y) (hf : Measurable f) :
    ¬ (∀ x y : C, f x = f y ↔ E0 x.val y.val) := by
  intro hs
  obtain ⟨y,hy⟩ := e0_generically_constant_on_residual hCB hC hf
    (fun x z he => (hs x z).mpr he)
  obtain ⟨x,hx,ex⟩ := (dense_of_mem_residual hy).nonempty
  have hbad := e0_class_meagre x
  have hemm : (∅ : Set Cantor) ∈ residual Cantor := by
    filter_upwards [hy,hbad] with z hz hzn
    obtain ⟨hz,hzf⟩ := hz
    exact hzn ((hs ⟨x,hx⟩ ⟨z,hz⟩).mp (ex.trans hzf.symm))
  exact Set.notMem_empty _ ((dense_of_mem_residual hemm).nonempty.choose_spec)

end InvariantsUniversality.AnchorLookup

end

