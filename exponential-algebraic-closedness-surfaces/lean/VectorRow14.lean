module
public import RowCatalogue14
public import TameClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.VectorRow14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Trace14 Uniform.Capture14
open HorizontalChain14 hiding RowState Refines probe probe_form coord_smooth probe_clocks catalogue_step bank_range bank_step
/-- Uniform jet state for arbitrary finite target dimension. -/
def RowState (m k b B : ℕ) (G : Space 2 → Space n) :=
  (∀ u, cube u → ContDiffAt ℝ m G u) ∧
    ∀ (j : Fin n) a, a ≤ k → ∀ l, l ≤ b → ∀ u, cube u →
      |Uniform.SurfaceSigns.mixed (fun z => G z j) (word a l) u| ≤ B

def Refines (M : Set (Space 2 → Space n)) (m k b K C : ℕ) (G : Space 2 → Space n) :=
  ∃ L : Fin K → Space 2 → Space n, ∀ u, cube u → ∃ i, L i ∈ M ∧
    RowState m k b C (L i) ∧ (∀ z, cube z → ∃ p, cube p ∧ L i z = G p) ∧
    ∃ v, cube v ∧ L i v = G u

def probe (D : Bank flag 2 n) (k b : ℕ) (a : Fin n × Fin (b+1))
    (p : D.Param → ℝ) := Uniform.SurfaceSigns.mixed (fun z => D.eval p z a.1) (word k a.2.val)

theorem probe_form (D : Bank flag 2 n) (k b : ℕ) (a : Fin n × Fin (b+1)) :
    SliceGraph flag (probe D k b a) :=
  mixedForm (f := fun p u => D.eval p u a.1) (D.form a.1) (word k a.2.val)

theorem coord_smooth {m : ℕ} {G : Space 2 → Space n} (hs : ∀ u, cube u → ContDiffAt ℝ m G u) (j : Fin n) :
    Smooth m (fun z => G z j) {u | cube u} := fun z hz => contDiffAt_pi.mp (hs z hz) j

theorem probe_clocks [NeZero n] (un : Scalar flag) (D : Bank flag 2 n) (m k b B : ℕ) (hm : k+b+1 ≤ m) :
    ∃ W : Set (Space 1 → Space 1), Catalogue flag W ∧ ∃ K C, ∀ p,
      RowState m k (b+1) B (D.eval p) → SmoothProbes W m K C (fun i => probe D k b i p) := by
  letI := D.finite
  let good := fun p => RowState m k (b+1) B (D.eval p)
  apply tame_uniform_clocks un good (probe_form D k b) B B m
  · intro i p hp x y hx hy
    have hi := i.2.isLt
    exact hp.2 i.1 k le_rfl i.2.val (by omega) _ (pair_cube hx hy)
  · intro i p hp x y hx hy
    have hi := i.2.isLt
    have h := (coord_smooth hp.1 i.1).lower (l:=(word k i.2.val).length+1) (by simp [word];omega)
    exact ((Smooth.mixed (cube_open 2) _ h) _ (pair_cube hx hy)).differentiableAt (by simp)
  intro i p hp x y hx hy
  have hi := i.2.isLt
  have he := move_vertical (cube_open 2) k i.2.val ((coord_smooth hp.1 i.1).lower (by omega)) (pair_cube hx hy)
  exact (show |dy (probe D k b i p) x y| = _ from congrArg abs he).le.trans
    (hp.2 i.1 k le_rfl _ (by omega) _ (pair_cube hx hy))


theorem bank_range (D : Bank flag 2 n) : Catalogue flag (range D.eval) := by
  refine ⟨1,fun _ => D,?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨0,p,rfl⟩

theorem bank_step [NeZero n] (un : Scalar flag) (D : Bank flag 2 n) (m k b B : ℕ) (hm : k+b+1 ≤ m) :
    ∃ N, Catalogue flag N ∧ ∃ K C, ∀ p, RowState m k (b+1) B (D.eval p) →
      Refines N m (k+1) b K C (D.eval p) := by
  obtain ⟨W,hw,K,L,h⟩ := probe_clocks un D m k b B hm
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

theorem Refines.enlarge {M N : Set (Space 2 → Space n)} {m k b K C K' C' : ℕ}
    {G : Space 2 → Space n} (h : Refines M m k b K C G)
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
theorem catalogue_step [NeZero n] (un : Scalar flag) {M : Set (Space 2 → Space n)} (hc : Catalogue flag M) (m k b B : ℕ)
    (hm : k+b+1 ≤ m) : ∃ N, Catalogue flag N ∧ ∃ K C, ∀ G ∈ M,
      RowState m k (b+1) B G → Refines N m (k+1) b K C G := by
  classical
  obtain ⟨n,D,hD⟩ := hc
  choose N hn K C H using fun i => bank_step un (D i) m k b B hm
  obtain ⟨K',hk⟩ := Finite.bddAbove_range K
  obtain ⟨C',hC⟩ := Finite.bddAbove_range C
  refine ⟨{g | ∃ i, g ∈ N i},finite_union N hn,K',C',?_⟩
  intro G hG hstate
  obtain ⟨i,p,rfl⟩ := hD G hG
  exact (H i p hstate).enlarge (fun _ hg => ⟨i,hg⟩) (hk (mem_range_self i)) (hC (mem_range_self i))

end EAC.ResultI.Count.HP.Geo.VectorRow14

