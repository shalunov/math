module
public import RowState14
public import HorizontalCatalogue14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns Uniform.Trace14 Uniform.Capture14

theorem bank_range (D : Bank false 2 3) : Catalogue false (range D.eval) := by
  refine ⟨1,fun _ => D,?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨0,p,rfl⟩

theorem bank_step (D : Bank false 2 3) (m k b B : ℕ) (hm : k+b+1 ≤ m) :
    ∃ N, Catalogue false N ∧ ∃ K C, ∀ p, RowState m k (b+1) B (D.eval p) →
      Refines N m (k+1) b K C (D.eval p) := by
  obtain ⟨W,hw,K,L,h⟩ := probe_clocks D m k b B hm
  obtain ⟨C,hC⟩ := row_advance k (L+1) B L (by omega)
  refine ⟨horizontals (range D.eval) W,horizontals_catalogue (bank_range D) hw,K,C,?_⟩
  intro p hg
  obtain ⟨X,hX,hc⟩ := h p hg
  let G := D.eval p
  refine ⟨fun i => G ∘ horizontal (X i),?_⟩
  intro u hu
  obtain ⟨i,s,hs,es,hw,hi⟩ := hc (u 0) (hu 0)
  have hh (z : Space 2) (hz : cube z) : cube (horizontal (X i) z) :=
    pair_cube (hi (z 0) (hz 0)).1 (hz 1)
  refine ⟨i,⟨G,mem_range_self _,X i,hw,rfl⟩,⟨?_,?_⟩,
    (fun z hz => ⟨horizontal (X i) z,hh z hz,rfl⟩),![s,u 1],pair_cube hs (hu 1),?_⟩
  · intro z hz
    exact (hg.1 _ (hh z hz)).comp z (horizontal_smooth (hX i _ (hz 0)).1)
  · intro j a ha l hl z hz
    let F := fun v => G v j
    have hXz := hi (z 0) (hz 0)
    have hx := hX i (z 0) (hz 0)
    have ho : ContDiffAt ℝ (k+1 : ℕ) (rowFn F l (z 1)) (X i (z 0)) :=
      smooth_rowFn (coord_smooth hg.1 j) (by omega) hXz.1 (hz 1)
    have hx' : ContDiffAt ℝ (k+1 : ℕ) (X i) (z 0) :=
      hx.1.of_le (by exact_mod_cast (show k+1 ≤ m by omega))
    have hb' (a : ℕ) (_ : 1≤a) (ha' : a≤k+1) :
        |iteratedDeriv a (X i) (z 0)| ≤ (L+1 : ℕ) :=
      (hx.2 a (by omega)).trans (by exact_mod_cast Nat.le_succ L)
    have hlow (v : ℕ) (hv : v≤k) : |Uniform.SurfaceSigns.mixed F (word v l) ![X i (z 0),z 1]| ≤ B :=
      hg.2 j v hv l (by omega) _ (pair_cube hXz.1 (hz 1))
    have hnew := hXz.2 (j,⟨l,by omega⟩) (z 1) (hz 1)
    have res := hC F (X i) l (z 0) (z 1) ho hx' hb' hlow hnew a ha
    rw [vec_eq] at res
    exact res
  change G (horizontal (X i) ![s,u 1]) = G u
  apply congrArg G
  change ![X i s,u 1] = u
  rw [es,vec_eq]

theorem Refines.enlarge {M N : Set (Space 2 → Space 3)} {m k b K C K' C' : ℕ}
    {G : Space 2 → Space 3} (h : Refines M m k b K C G)
    (hs : M ⊆ N) (hk : K ≤ K') (hC : C ≤ C') : Refines N m k b K' C' G := by
  classical
  obtain ⟨L,H⟩ := h
  let e : Fin K ↪ Fin K' := Fin.castLEEmb hk
  let L' := Function.extend e L (fun _ => G)
  refine ⟨L',?_⟩
  intro u hu
  obtain ⟨i,hM,ha,hsub,hcov⟩ := H u hu
  have he : L' (e i) = L i := e.injective.extend_apply _ _ _
  refine ⟨e i,he ▸ hs hM,he ▸ ⟨ha.1,?_⟩,he ▸ hsub,he ▸ hcov⟩
  intro j a aa l ll z hz
  exact (ha.2 j a aa l ll z hz).trans (by exact_mod_cast hC)

/-- Uniform horizontal induction on fixed definable chart catalogues.
The quantifier order is catalogue and numerical bounds before the old plot
and its coefficients. Only the genuinely active new charts need be smooth. -/
theorem catalogue_step {M : Set (Space 2 → Space 3)} (hc : Catalogue false M) (m k b B : ℕ)
    (hm : k+b+1 ≤ m) : ∃ N, Catalogue false N ∧ ∃ K C, ∀ G ∈ M,
      RowState m k (b+1) B G → Refines N m (k+1) b K C G := by
  classical
  obtain ⟨n,D,hD⟩ := hc
  choose N hn K C H using fun i => bank_step (D i) m k b B hm
  obtain ⟨K',hk⟩ := Finite.bddAbove_range K
  obtain ⟨C',hC⟩ := Finite.bddAbove_range C
  refine ⟨{g | ∃ i, g ∈ N i},finite_union N hn,K',C',?_⟩
  intro G hG hstate
  obtain ⟨i,p,rfl⟩ := hD G hG
  exact (H i p hstate).enlarge (fun _ hg => ⟨i,hg⟩) (hk (mem_range_self i)) (hC (mem_range_self i))

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
