module
public import SurfaceCount14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceCount
open Path.RealSigns
variable {I : Type} {n : ℕ}

def contParams (X : Type) [TopologicalSpace X] : Params X where
  test := Continuous
  const _ := continuous_const
  add := Continuous.add
  mul := Continuous.mul

/-- A finite Boolean combination of continuous sign atoms has locally constant truth value
on a residual set. Quantifier elimination supplies the required presentation for each fiber. -/
theorem semi_generic {X : Type} [TopologicalSpace X] {P : X → Prop}
    (h : Semi (contParams X) P) :
    ∀ᶠ z in residual X, ∀ᶠ v in 𝓝 z, P v ↔ P z := by
  induction h with
  | @pos f hf =>
    let S := {z | 0 < f z}
    have ho : IsOpen S := isOpen_lt continuous_const (show Continuous f from hf)
    have hc : interior (frontier S) = ∅ := by
      rw [← frontier_compl S]
      exact interior_frontier ho.isClosed_compl
    have he : (frontier S)ᶜ ∈ residual X :=
      residual_of_dense_open isClosed_frontier.isOpen_compl
        (interior_eq_empty_iff_dense_compl.mp hc)
    filter_upwards [he] with z hz
    have hh : z ∈ interior S ∪ interior Sᶜ := by rwa [← compl_frontier_eq_union_interior]
    rcases hh with hp|hp
    · filter_upwards [mem_interior_iff_mem_nhds.mp hp] with v hv
      exact iff_of_true hv (interior_subset (s := S) hp)
    · filter_upwards [mem_interior_iff_mem_nhds.mp hp] with v hv
      exact iff_of_false hv (interior_subset (s := Sᶜ) hp)
  | neg _ ih =>
    filter_upwards [ih] with z hz
    exact hz.mono fun _ hv => not_congr hv
  | conj _ _ hi hj =>
    filter_upwards [hi,hj] with z h₁ h₂
    filter_upwards [h₁,h₂] with v h₃ h₄
    exact and_congr h₃ h₄

theorem generic_false {P : Space n → Prop} (hf : Form false (vars n) P) :
    ∀ᶠ z in residual (Space n), ∀ᶠ v in 𝓝 z, P v ↔ P z := by
  apply semi_generic
  apply eliminate (projection tarski_query) hf (contParams (Space n)) id
  rintro _ ⟨i,rfl⟩
  simp only [Pair,id_eq,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨continuous_apply i,continuous_const⟩

/-- No analytic unary-tameness assumption: for any semialgebraic surface family in a fixed
format, the base of the exceptional positive-dimensional vertical fibers actually drops
dimension. Holds in arbitrary codimension-one ambient dimension and without boundedness. -/
theorem semi_bad_interior {F : (I → ℝ) → Set (Space (n+1))} (hf : Format false F)
    (x : I → ℝ) (hd : DimLE n (F x)) : interior (bad F x) = ∅ := by
  let P := fun (z : Space n) (y : ℝ) => Local.put y z ∈ F x
  have hs : Local.sectionSet P = F x := by
    ext z
    change Local.put (z 0) (Fin.tail z) ∈ F x ↔ _
    rw [Local.put,Fin.cons_self_tail]
  have h0 : interior (Local.sectionSet P) = ∅ := by
    rw [hs]
    simpa only [Function.Embedding.refl_apply,Function.comp_def,Set.image_id'] using
      hd (Function.Embedding.refl (Fin (n+1)))
  let R := fun (l r : ℚ) (z : Space n) => ∀ y ∈ Ioo (l:ℝ) r, P z y
  have form (l r : ℚ) : Form false (vars n) (R l r) := by
    let W := vars n
    have hv : V false W (fun z : Space n => z) := fun i => .var ⟨i,rfl⟩
    have hx : V false W (fun _ : Space n => x) := fun i => c (x i)
    apply allR (fun z y => y ∈ Ioo (l:ℝ) r → P z y)
    exact imp ((lt (c l) (fresh false W)).conj (lt (fresh false W) (c r)))
      (evalFormat hf (wv hx) (putTerms (fresh false W) (wv hv)))
  have H : ∀ᶠ z in residual (Space n), ∀ l r : ℚ,
      ∀ᶠ v in 𝓝 z, R l r v ↔ R l r z :=
    eventually_countable_forall.mpr fun l =>
      eventually_countable_forall.mpr fun r => generic_false (form l r)
  by_contra hn
  obtain ⟨z,hb,hz⟩ := Local.inside_residual isOpen_interior (nonempty_iff_ne_empty.mpr hn) H
  obtain ⟨a,d,had,sub⟩ := isOpen_interior.exists_Ioo_subset
    (interior_subset hb : z ∈ bad F x)
  obtain ⟨l,r,hlr,hs'⟩ := Local.rat_inside had
  have hp : R l r z := fun y hy => interior_subset (s := {y : ℝ | Local.put y z ∈ F x}) (sub (hs' hy))
  have hi : z ∈ interior {w | R l r w} :=
    mem_interior_iff_mem_nhds.mpr ((hz l r).mono fun v hv => hv.mpr hp)
  have he := Local.empty_rectangle (P := P) h0 hlr
  exact (show z ∈ (∅ : Set (Space n)) from he ▸ hi)

theorem semi_bad_lower {F : (I → ℝ) → Set (Space (n+2))} (hf : Format false F)
    (x : I → ℝ) (hd : DimLE (n+1) (F x)) : DimLE n (bad F x) :=
  lower_of_empty (semi_bad_interior hf x hd)

end EAC.ResultI.Count.HP.Uniform.SurfaceCount
end
