module
public import WovenCharts14
public import ChartFrechet14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.Transfer14
variable {p r B : ℕ} {X : Type} {L : Filter X} [NeBot L] {T : X→Data p} {D : Data p}
def Converges (L : Filter X) (r : ℕ) (T : X→Data p) (D : Data p) :=
  ∀a,(∀i,a i≤r)→∀z,cube z→Tendsto (fun s=>T s a z) L (𝓝 (D a z))

theorem limit_bound (hd : Converges L r T D) (hb : ∀ᶠ s in L, TableBound r B (T s)) :
    TableBound r B D := by
  intro a ha z hz
  exact le_of_tendsto (hd a ha z hz).abs (hb.mono fun s h=>h a ha z hz)

/-- Quadratic Taylor inequalities survive pointwise convergence of the full
transverse table. No uniform convergence in the transverse variable is
assumed or concluded. -/
theorem limit_frechet (hd : Converges L r T D)
    (hh : ∀ᶠ s in L, Coherent r (T s) ∧ TableBound r B (T s))
    {a : Index p} (ha : ∀i,a i+1<r) {z : Space p} (hz : cube z) :
    HasFDerivAt (D a) (tableGradient D a z) z := by
  have bound {v : Space p} (hv : cube v) :
      |D a v - D a z - tableGradient D a z (v-z)| ≤ ((p:ℝ)^2*B)*‖v-z‖^2 := by
    let h0 (i) := (show a i≤r by have:=ha i;omega)
    have hB (j i) : bump a j i ≤ r := by have:=ha i;unfold bump;split <;> omega
    have hg : Tendsto (fun s=>tableGradient (T s) a z (v-z)) L (𝓝 (tableGradient D a z (v-z))) := by
      simp only [tableGradient_apply]
      exact tendsto_finsetSum _ (fun j _=>tendsto_const_nhds.mul (hd _ (hB j) _ hz))
    exact le_of_tendsto (((hd a h0 _ hv).sub (hd a h0 _ hz)).sub hg).abs
      (hh.mono fun s h=>table_quadratic h.1 h.2 ha hz hv)
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let C : ℝ := (p:ℝ)^2*B
  have hc : 0 ≤ C := by dsimp [C];positivity
  have hp : 0 < ε/(C+1) := by positivity
  filter_upwards [(cube_open p).mem_nhds hz,Metric.ball_mem_nhds z hp] with v hv hzy
  have hδ : ‖v-z‖ < ε/(C+1) := by simpa [Metric.mem_ball,dist_eq_norm] using hzy
  have h := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hδ
  have hε : C*‖v-z‖ ≤ ε := by nlinarith [norm_nonneg (v-z)]
  change |D a v-D a z-tableGradient D a z (v-z)| ≤ ε*‖v-z‖
  exact (bound hv).trans (by calc C*‖v-z‖^2 = (C*‖v-z‖)*‖v-z‖ := by ring
                                  _ ≤ _ := mul_le_mul_of_nonneg_right hε (norm_nonneg _))

theorem limit_coherent (hd : Converges L (r+2) T D)
    (hh : ∀ᶠ s in L, Coherent (r+2) (T s) ∧ TableBound (r+2) B (T s)) :
    StrongCoherent r D := by
  intro a ha x y hx hy _ t ht
  have hF := limit_frechet hd hh (a:=a) (fun i=>by have:=ha i;omega) (segment hx hy ht)
  have hm : HasDerivAt (mix x y) (y-x) t := by
    apply hasDerivAt_pi.mpr; intro i
    simpa only [mix,Pi.sub_apply,one_mul] using (((hasDerivAt_id' t).mul_const (y i-x i)).const_add (x i))
  have out := hF.comp_hasDerivAt t hm
  rw [tableGradient_apply] at out
  exact out

end EAC.ResultI.Count.HP.Geo.Transfer14
