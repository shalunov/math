module
public import Steiner.Cramer

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner.Density
open Filter Topology
noncomputable section

lemma spanning {n : I → V} (hd : ∀ i, vol n i ≠ 0)
    (hs : ∀ i, ⟪n i,vertex n i⟫ < 1) (x : V) :
    ∃ w : I → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • vertex n i) = x := by
  let b := fun i => (1 - ⟪n i,x⟫) / (1 - ⟪n i,vertex n i⟫)
  let w := fun i => if i = 0 then (1-b 1-b 2-b 3) else b i
  have sum : (∑ i, w i) = 1 := by simp [w,Fin.sum_univ_four]; ring
  refine ⟨w,sum,?_⟩
  have h (j : I) (hj : j ≠ 0) : ⟪n j,∑ i, w i • vertex n i⟫ = ⟪n j,x⟫ := by
    have eq : ∑ i, w i * (1-⟪n j,vertex n i⟫) = 1 - ⟪n j,x⟫ := by
      rw [Finset.sum_eq_single j,show w j = b j by simp [w,hj]]
      · exact div_mul_cancel₀ _ (sub_pos.mpr (hs j)).ne'
      · intro k _ hk; rw [incidence (hd k) hk.symm,sub_self,mul_zero]
      simp
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sum] at eq
    rw [inner_sum]
    simp only [real_inner_smul_right]
    linarith only [eq]
  apply eq_of_dots (hd 0)
  · exact h _ (by decide)
  · exact h _ (by decide)
  exact h _ (by decide)

def frame (n : I → V) (hu : ∀ i, ‖n i‖ = 1) (hd : ∀ i, vol n i ≠ 0)
    (hs : ∀ i, ⟪n i,vertex n i⟫ < 1) : Frame :=
  ⟨vertex n,n,hu,fun {_ j} h => incidence (hd j) h,hs,spanning hd hs⟩

lemma volCont (i : I) : Continuous (fun n : I → V => vol n i) := by
  simp [vol,det,mul3,cross]
  fun_prop

lemma vertexCont {n : I → V} {i : I} (h : vol n i ≠ 0) :
    ContinuousAt (fun m => vertex m i) n := by
  let f := fun (m : I → V) => top (m (j1 i)).ofLp (m (j2 i)).ofLp (m (j3 i)).ofLp
  have a (j : Fin 3) : Continuous (fun m => f m j) := by
    fin_cases j <;> simp [f,top,cross] <;> fun_prop
  have b (j : Fin 3) : ContinuousAt (fun m => f m j / vol m i) n :=
    (a j).continuousAt.div (volCont i).continuousAt h
  let c := fun m => fun j => f m j / vol m i
  have hc : ContinuousAt c n := continuousAt_pi.mpr b
  have e : (fun m => vertex m i) = (WithLp.toLp 2) ∘ c := by
    funext m
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  rw [e]
  exact (PiLp.continuous_toLp _ _).continuousAt.comp hc

def Separated (T : Frame) := ∀ ⦃i j : I⦄, i ≠ j → 0 < T.δ i j

lemma perturb (T : Frame) (h : Separated T) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Frame, (∀ i, ‖U.v i - T.v i‖ < ε) ∧ Separated U ∧
      (∀ i, VRep (U.n i) (nr i)) ∧ (∀ i, U.v i = vertex U.n i) := by
  choose n hu hr ht using fun i => approxUnit i (T.n i) (T.unit i)
  let N := fun k i => n i k
  have hn : Tendsto N atTop (𝓝 T.n) := tendsto_pi_nhds.mpr ht
  have hv (i : I) : Tendsto (fun k => vertex (N k) i) atTop (𝓝 (T.v i)) := by
    rw [← recover_vertex T i]
    exact (vertexCont (nonsingular T i)).tendsto.comp hn
  have hg : ∀ᶠ k in atTop, ∀ i, vol (N k) i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact (((volCont i).continuousAt.tendsto.comp hn)).eventually (eventually_ne_nhds (nonsingular T i))
  have hi : ∀ᶠ k in atTop, ∀ i, ⟪N k i,vertex (N k) i⟫ < 1 := by
    apply eventually_all.mpr
    intro i
    exact ((ht i).inner (hv i)).eventually (gt_mem_nhds (T.inside i))
  have hc : ∀ᶠ k in atTop, ∀ i, ‖vertex (N k) i-T.v i‖ < ε := by
    apply eventually_all.mpr
    intro i
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hv i) ε hε
  have hp : ∀ᶠ k in atTop, ∀ i j, i ≠ j →
      0 < gap ‖vertex (N k) i‖ ‖vertex (N k) j‖ ⟪vertex (N k) i, vertex (N k) j⟫ := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases ij : i = j
    · exact Eventually.of_forall (fun _ h => (h ij).elim)
    have lim : Tendsto (fun k =>
        gap ‖vertex (N k) i‖ ‖vertex (N k) j‖ ⟪vertex (N k) i, vertex (N k) j⟫)
        atTop (𝓝 (T.δ i j)) :=
      (((hv i).norm.add tendsto_const_nhds).mul ((hv j).norm.add tendsto_const_nhds)).sub
        (tendsto_const_nhds.mul (((hv i).inner (hv j)).add tendsto_const_nhds))
    exact (lim.eventually (lt_mem_nhds (h ij))).mono fun _ hk _ => hk
  obtain ⟨k,hk,he,hc',hp'⟩ := (hg.and (hi.and (hc.and hp))).exists
  exact ⟨frame (N k) (fun i => hu i k) hk he,hc',fun {_ _} ht => hp' _ _ ht,
    fun i => hr i k,fun _ => rfl⟩

end
end Steiner.Density
