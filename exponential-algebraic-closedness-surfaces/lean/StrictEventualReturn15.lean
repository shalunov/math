module
public import StrictUniformChowReturn15
public import StrictDistinctWeights15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n m q:ℕ} {T:Type}
theorem chop_eventually {P:ℕ→Prop} (N:ℕ) (h:∀ᶠ j in atTop,P (j+N)) :∀ᶠ j in atTop,P j:=by
  obtain ⟨M,hm⟩:=eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨M+N,fun j hj=>?_⟩
  simpa only [Nat.sub_add_cancel (show N≤j by omega)] using hm (j-N) (by omega)

theorem unchop_return (X:ℕ→T→Set (Vec n)) (K:Set T) (S:Set (Vec n)) (N:ℕ)
    (h:UniformAffineReturn (fun j=>X (j+N)) K S) :UniformAffineReturn X K S :=
  ⟨fun F cp dis=>chop_eventually N (h.1 F cp dis),fun F cp sub e ep=>chop_eventually N (h.2 F cp sub e ep)⟩

theorem uniform_eventual_return (v:HExp q (n+1) m) (X:ℕ→T→Set (Vec n)) (c:ℕ→T→Vec m)
    (D:ℕ→T→Vec (n+1)) (K:Set T) (C:ℕ→T→Vec m) (s:Vec m)
    (ok:∀ᶠ j in atTop,∀t∈K,(∀i,D j t i≠0) ∧
      (∀H,HEval v (c j t) H=0 ↔∃z∈projectiveLocus (X j t),‖z‖=1∧Through H z) ∧
      (∀H,HEval v (C j t) H=0 ↔HEval v (scaledRecord v (c j t) (D j t)) H=0))
    (lim:TendstoUniformlyOn C (fun _=>s) atTop K) (nz:∃J,HEval v s J≠0) :
    UniformAffineReturn (fun j t=>diagAffine (D j t) '' X j t) K {z|Fin.cons 1 z∈HSupport v s} := by
  obtain ⟨N,valid⟩:=eventually_atTop.mp ok
  apply unchop_return _ _ _ N
  let j (l:ℕ):=l+N
  have jt:Tendsto j atTop atTop:=tendsto_atTop_mono (fun l=>Nat.le_add_right l N) tendsto_id
  have cert (l:ℕ) (t) (ht:t∈K):=valid (j l) (Nat.le_add_left N l) t ht
  exact uniform_actual_return v _ (fun l=>c (j l)) _ K (fun l t ht=>(cert l t ht).1)
    (fun l t ht=>(cert l t ht).2.1) _ (fun l t ht=>(cert l t ht).2.2) s (lim.seq_tendstoUniformlyOn j jt) nz

theorem uniform_pred {E:Type*} [PseudoMetricSpace E] (p:ℕ→T→E) (x:E) (K:Set T)
    (lim:TendstoUniformlyOn p (fun _=>x) atTop K) {P:E→Prop} (h:∀ᶠ y in 𝓝 x,P y) :
    ∀ᶠ j in atTop,∀t∈K,P (p j t) := by
  obtain ⟨e,ep,inside⟩:=Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim e ep] with j hj t ht
  apply inside
  simpa only [Metric.mem_ball,dist_comm] using hj t ht

theorem ratio_zeros (v:HExp q n m) (c:Vec m) (k:Fin m) (nz:c k≠0) (H:HBlocks q n) :
    HEval v (ratio c k) H=0 ↔ HEval v c H=0 := by
  have eq:ratio c k=(c k)⁻¹ • c:=by ext i;simp [ratio,div_eq_mul_inv,mul_comm]
  rw [eq,heval_multiple,mul_eq_zero,or_iff_right (inv_ne_zero nz)]
end EAC.ResultI.Return14
end
