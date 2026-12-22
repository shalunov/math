module
public import MinorFormula14
public import Mathlib.Topology.Algebra.Module.Cardinality
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Generic14 SurfaceCount SurfaceSigns Tame14
variable {I : Type} {p n r N : ℕ} {b : Bool}

def fibre (F : (I → ℝ) → Set (Space p)) (f : (I → ℝ) → Space p → Space n)
    (s : Index p n) (x : I → ℝ) (v : Space p) := {z ∈ F x | Wins (f x) z s ∧ minorMap (f x) s z = v}

theorem fibre_discrete {F : (I → ℝ) → Set (Space p)} {f : (I → ℝ) → Space p → Space n} (s : Index p n)
    {x : I → ℝ} (v : Space p) (hN : 0<N) (hreg : ∀z∈F x, ContDiffAt ℝ N (f x) z) :
    IsDiscrete (fibre F f s x v) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨g,_,gT,_,_⟩ := inverse_minor hN (hreg z hz.1) hz.2.1
  have ez : g v = z := hz.2.2 ▸ gT.self_of_nhds
  obtain ⟨O,hO,ho,hzO⟩ := mem_nhds_iff.mp gT
  refine ⟨O,ho,eq_singleton_iff_unique_mem.mpr ⟨⟨hzO,hz⟩,?_⟩⟩
  rintro w ⟨hw,hv⟩
  have e := hO hw
  change g (minorMap (f x) s w) = w at e
  rw [hv.2.2,ez] at e
  exact e.symm

def rankTest (F : (I → ℝ) → Set (Space p)) (f : (I → ℝ) → Space p → Space n) (s : Index p n)
    (j : Fin p) (q : I ⊕ Fin p → ℝ) (_ y : ℝ) :=
  ∃ z ∈ fibre F f s (q ∘ Sum.inl) (q ∘ Sum.inr), z j = y

theorem fibre_test {α : Type} {U : Set (α → ℂ)} {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x z => f x z j))
    (s : Index p n) {x : α → I → ℝ} {v z : α → Space p} (hx : V b U x) (hv : V b U v) (hz : V b U z) :
    Form b U (fun a => z a ∈ fibre F f s (x a) (v a)) := by
  refine (evalFormat hF hx hz).conj ((evalFormat (wins_format hf s) hx hz).conj ?_)
  apply (Form.all _ (fun i => extend_graph hf (s i) hx hz (hv i))).congr
  exact fun a => ⟨fun h => funext h,fun e i => congrFun e i⟩

theorem rankTest_form {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x z => f x z j))
    (s : Index p n) (j : Fin p) : Rel b (rankTest F f s j) := by
  intro α U q _ y hq _ hy
  apply exV (fun a z => z ∈ fibre F f s (q a ∘ Sum.inl) (q a ∘ Sum.inr) ∧ z j = y a)
  exact (fibre_test hF hf s (fun i => old (hq (.inl i)) p) (fun i => old (hq (.inr i)) p) (freshV b U p)).conj
    (eq (freshV b U p j) (old hy p))

/-- All regular maximal-minor branches of the nonlinear square projection are
captured by a fixed finite bank of full-vector inverse selectors, including when
the fibre cardinality drops; no global injectivity or properness is assumed. -/
theorem inverse_ranks [Fintype I] (u : Scalar b) {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x z => f x z j))
    (s : Index p n) (hN : 0<N) :
    ∃ K : ℕ, ∃ G : Fin K → (I → ℝ) → Space p → Space p,
      (∀ i j, SliceGraph b (fun x v => G i x v j)) ∧ ∀ x, (∀z∈ F x, ContDiffAt ℝ N (f x) z) →
      ∀ v z, z ∈ fibre F f s x v → ∃ i, G i x v = z := by
  classical
  choose k hk using fun j => parameter_bound u (R := rankTest F f s j) (rankTest_form hF hf s j)
  choose g hg cg using fun j => ranks (k j) (R := rankTest F f s j) (rankTest_form hF hf s j)
  let J := ∀ j, Fin (k j)
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,fun i x v j => g j (e.symm i j) (Sum.elim x v) 0,?_,?_⟩
  · intro i j α U x v y hx hv hy
    apply hg j _ (x := fun a => Sum.elim (x a) (v a)) _ (c 0) hy
    rintro (i|j);exact hx i;exact hv j
  intro x hr v z hz
  have cnt : (fibre F f s x v).Countable :=
    (IsLindelof.of_coe : IsLindelof (fibre F f s x v)).countable_of_isDiscrete (fibre_discrete s v hN hr)
  have emp (j : Fin p) : interior {y | rankTest F f s j (Sum.elim x v) 0 y} = ∅ := by
    have hc : ((fun z : Space p => z j) '' fibre F f s x v).Countable := cnt.image _
    exact interior_eq_empty_iff_dense_compl.mpr (hc.dense_compl ℝ)
  choose t ht using fun j => cg j (Sum.elim x v) 0 (hk j _ 0 (emp j)) (z j) ⟨z,hz,rfl⟩
  refine ⟨e t,?_⟩
  funext j
  simpa using ht j
end EAC.ResultI.Count.HP.Uniform.Minor14
end
