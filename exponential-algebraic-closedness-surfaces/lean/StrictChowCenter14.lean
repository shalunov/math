module
public import StrictTransverseReturn14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Return14

/-- A moving affine pencil with a limiting root produces central points
on an actual selected subsequence of the variety. A fixed degree bound
suffices and the limiting root can have arbitrary multiplicity. Only a
scalar separation on the specific limiting sliced support is needed. -/
theorem center_from_pencil {E T : Type} [PseudoMetricSpace E]
    (Q : ℕ→Set T) (c : ℕ→T→E) (B S : Set E) (anchor : E) (sep : E→ℂ)
    (P : ℕ→Polynomial ℂ) (M : ℕ) (compact : IsCompact B)
    (bound : ∀j,∀x∈Q j,c j x∈B) (upper : UpperSupport Q c S)
    (continuous : ContinuousOn sep B)
    (separates : ∀y∈B,y∈S→sep y=sep anchor→y=anchor)
    (mon : ∀j,(P j).Monic) (deg : ∀j,(P j).natDegree≤M)
    (vanish : Tendsto (fun j=>(P j).eval (sep anchor)) atTop (𝓝 0))
    (lift : ∀j b,(P j).eval b=0→∃x∈Q j,sep (c j x)=b) :
    ∃ j : ℕ→ℕ,∃x : ℕ→T,Tendsto j atTop atTop ∧ (∀k,x k ∈ Q (j k)) ∧
      Tendsto (fun k=>c (j k) (x k)) atTop (𝓝 anchor) := by
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have pos (k : ℕ) : 0<δ k := by dsimp [δ]; positivity
  have one (k : ℕ) : δ k≤1 := by dsimp [δ]; apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).mpr; simp
  have pick (k : ℕ) : ∃j≥k,∃x∈Q j,dist (sep anchor) (sep (c j x))<δ k := by
    have eventual : ∀ᶠ j in atTop,‖(P j).eval (sep anchor)‖ < δ k^M :=
      vanish.norm.eventually_lt_const (by rw [norm_zero]; exact pow_pos (pos k) _)
    obtain ⟨j,ge,small⟩ := ((eventually_ge_atTop k).and eventual).exists
    obtain ⟨b,root,close⟩ := Normal14.near_root_of_small (P j) (mon j) (sep anchor) (pos k)
      (small.trans_le (pow_le_pow_of_le_one (pos k).le (one k) (deg j)))
    obtain ⟨x,hx,eq⟩ := lift j b root
    exact ⟨j,ge,x,hx,eq ▸ close⟩
  choose j large x mem near using pick
  have jt : Tendsto j atTop atTop := tendsto_atTop_mono large tendsto_id
  obtain ⟨b,hb,k,mono,lim⟩ := compact.tendsto_subseq fun i=>bound (j i) _ (mem i)
  have sk := jt.comp mono.tendsto_atTop
  have hs := upper (j ∘ k) sk (x ∘ k) (fun i=>mem (k i)) b lim
  have lk : Tendsto (fun i=>sep (c (j (k i)) (x (k i)))) atTop (𝓝 (sep b)) :=
    (continuous b hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall fun i=>bound _ _ (mem _)⟩)
  have la : Tendsto (fun i=>sep (c (j i) (x i))) atTop (𝓝 (sep anchor)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _=>dist_nonneg) (fun i=>(dist_comm _ _).trans_le (near i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have eq := separates b hb hs (tendsto_nhds_unique lk (la.comp mono.tendsto_atTop))
  exact ⟨j ∘ k,x ∘ k,sk,fun i=>mem (k i),eq ▸ lim⟩

/-- Restricting a finite homogeneous polynomial record to a fixed affine
pencil is a polynomial combination in the scalar pencil coordinate. -/
def pencil {m : ℕ} (v : Fin m→Polynomial ℂ) (c : Vec m) : Polynomial ℂ :=
  ∑i,C (c i) * v i

theorem pencil_eval {m : ℕ} (v : Fin m→Polynomial ℂ) (c : Vec m) (b : ℂ) :
    (pencil v c).eval b = ∑i,c i*(v i).eval b := by simp [pencil,eval_finsetSum]

theorem pencil_vanish {m : ℕ} (v : Fin m→Polynomial ℂ) {c : ℕ→Vec m} {s : Vec m}
    (lim : Tendsto c atTop (𝓝 s)) (b : ℂ) (root : (pencil v s).eval b=0) :
    Tendsto (fun j=>(pencil v (c j)).eval b) atTop (𝓝 0) := by
  rw [← root]
  simp only [pencil_eval]
  exact tendsto_finsetSum _ fun i _=> (tendsto_pi_nhds.mp lim i).mul_const _

end EAC.ResultI.Return14
end
