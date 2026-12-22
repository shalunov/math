module
public import VerticalCuts14
public import ChartRegularity14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns

def SmoothTri (G : Space 2 → Space 2) := ∃ A L S, G = fibre A L S ∧ ∀ x ∈ Ioo (0:ℝ) 2,
    DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ L x ∧ DifferentiableAt ℝ S x

theorem smooth_of_slices {G : Space 2 → Space 2} (h : Triangular G)
    (hd : ∀ j a t, a ∈ Ioo (0:ℝ) 2 → t ∈ Ioo (0:ℝ) 2 →
      DifferentiableAt ℝ (fun y => G ![y,t] j) a) : SmoothTri G := by
  obtain ⟨A,L,S,rfl⟩ := h
  refine ⟨A,L,S,rfl,?_⟩
  intro x hx
  have P := hd 1 x (1/2) hx (by norm_num)
  have Q := hd 1 x (3/2) hx (by norm_num)
  change DifferentiableAt ℝ (fun y => L y+S y*(1/2)) x at P
  change DifferentiableAt ℝ (fun y => L y+S y*(3/2)) x at Q
  have DS : DifferentiableAt ℝ S x := by
    convert Q.sub P using 1
    funext y; change S y=(L y+S y*(3/2))-(L y+S y*(1/2));ring
  refine ⟨hd 0 x 1 hx (by norm_num),?_,DS⟩
  convert P.sub (DS.mul_const (1/2)) using 1
  funext y;change L y = (L y+S y*(1/2))-S y*(1/2);ring

theorem coordDiff {n} (j : Fin n) (x : Space n) : DifferentiableAt ℝ (fun u : Space n => u j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).differentiableAt

theorem SmoothTri.differentiableAt {G : Space 2 → Space 2} (h : SmoothTri G) {u} (hu : twice u) :
    DifferentiableAt ℝ G u := by
  obtain ⟨A,L,S,rfl,h⟩ := h
  obtain ⟨da,dl,ds⟩ := h _ (hu 0)
  apply differentiableAt_pi.mpr;intro j;fin_cases j
  · change DifferentiableAt ℝ (A ∘ (fun z : Space 2 => z 0)) u
    exact da.comp u (coordDiff 0 u)
  exact (dl.comp u (coordDiff 0 u)).add ((ds.comp u (coordDiff 0 u)).mul (coordDiff 1 u))

theorem from_joint {G : Space 2 → Space 2} (h : Triangular G)
    (hd : ∀ u, twice u → DifferentiableAt ℝ G u) : SmoothTri G := by
  apply smooth_of_slices h
  intro j a t ha ht
  have H := differentiableAt_pi.mp (hd _ (twice_vec ha ht)) j
  have hd' : DifferentiableAt ℝ (fun y : ℝ => (![y,t] : Space 2)) a := by
    apply differentiableAt_pi.mpr;intro k;fin_cases k
    · exact differentiableAt_id
    exact differentiableAt_const t
  exact H.comp a hd'

theorem twice_open : IsOpen {u : Space 2 | twice u} := by
  change IsOpen {u : Space 2 | ∀ i, u i ∈ Ioo (0:ℝ) 2}
  rw [show {u : Space 2 | ∀ i, u i ∈ Ioo (0:ℝ) 2} = ⋂ i : Fin 2, {u : Space 2 | u i ∈ Ioo (0:ℝ) 2} by ext; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem smooth_of_buffer {G : Space 2 → Space 2} (hT : Triangular G)
    {r B : ℕ} (hr : 0 < r) (hj : ∀ j, JetBound r B (fun u => G (twiceArg u) j)) : SmoothTri G :=
  smooth_of_slices hT (fun j _ _ ha ht => double_slice_diff G j hr (hj j) ha ht)

theorem smooth_rec {base g : Space 2 → Space 2} (hbase : SmoothTri base) (hg : SmoothTri g)
    (hT : Triangular (base ∘ (twiceArg ∘ g))) (hs : ∀ u, twice u → cube (g u)) :
    SmoothTri (base ∘ (twiceArg ∘ g)) := by
  apply from_joint hT
  intro u hu
  have hi : twice (twiceArg (g u)) := by
    intro j;change 0 < 2*g u j ∧ 2*g u j<2
    constructor <;> linarith [((hs u hu) j).1,((hs u hu) j).2]
  have dd : DifferentiableAt ℝ twiceArg (g u) := by
    apply differentiableAt_pi.mpr
    intro j;exact (differentiableAt_const (2:ℝ)).mul (coordDiff j _)
  exact (hbase.differentiableAt hi).comp u (dd.comp u (hg.differentiableAt hu))
end EAC.ResultI.Count.HP.Uniform.Trace14
end
