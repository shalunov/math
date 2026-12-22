module
public import StrictMovingRecords15
public import StrictChowSupport14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n m q:ℕ} {T:Type}
/-- Uniform on a family of parameters: no compact set off the limiting support is touched,
and every compact subset of the limit is uniformly approximated by every actual fibre. -/
def UniformAffineReturn (X:ℕ→T→Set (Vec n)) (K:Set T) (S:Set (Vec n)) : Prop :=
    (∀F:Set (Vec n),IsCompact F→Disjoint F S→
      ∀ᶠ j in atTop,∀t∈K,Disjoint (X j t) F) ∧
    ∀F:Set (Vec n),IsCompact F→F⊆S→∀ε:ℝ,0<ε→
      ∀ᶠ j in atTop,∀t∈K,∀z∈F,∃x∈X j t,dist x z<ε

theorem uniform_from_paths (X:ℕ→T→Set (Vec n)) (K:Set T) (S:Set (Vec n))
    (path:∀(j:ℕ→ℕ),Tendsto j atTop atTop→∀(t:ℕ→T),(∀l,t l∈K)→
      AffineReturn (fun l=>X (j l) (t l)) S) : UniformAffineReturn X K S := by
  constructor
  · intro F cp dis
    by_contra! bad
    have select (l:ℕ):∃j≥l,∃t∈K,∃x∈X j t,x∈F:=by
      obtain ⟨j,hj,t,ht,fail⟩:=frequently_atTop.mp bad l
      obtain ⟨x,hx,m⟩:=Set.not_disjoint_iff.mp fail
      exact ⟨j,hj,t,ht,x,hx,m⟩
    choose j ge t mem x hx hm using select
    obtain ⟨v,hv,b,mono,lim⟩:=cp.tendsto_subseq hm
    have hit:=(path j (tendsto_atTop_mono ge tendsto_id) t mem).1 b mono.tendsto_atTop (x∘b) (fun l=>hx _) v lim
    exact Set.disjoint_left.mp dis hv hit
  · intro F cp sub ε ep
    by_contra! bad
    have select (l:ℕ):∃j≥l,∃t∈K,∃z∈F,∀x∈X j t, ε≤dist x z :=
      frequently_atTop.mp bad l
    choose j ge t mem z mz far using select
    obtain ⟨v,hv,b,mono,lim⟩:=cp.tendsto_subseq mz
    have hit:=(path (j∘b) ((tendsto_atTop_mono ge tendsto_id).comp mono.tendsto_atTop)
      (t∘b) (fun i=>mem _)).2 v (sub hv) (ε/2) (half_pos ep)
    obtain ⟨l,⟨x,hx,near⟩,vl⟩:=(hit.and (Metric.tendsto_nhds.mp lim (ε/2) (half_pos ep))).exists
    change dist (z (b l)) v < ε/2 at vl
    exact ((dist_triangle x v (z (b l))).trans_lt (by rw [dist_comm v]; linarith)).not_ge (far (b l) x hx)

theorem uniform_actual_return (v:HExp q (n+1) m) (X:ℕ→T→Set (Vec n)) (c:ℕ→T→Vec m)
    (D:ℕ→T→Vec (n+1)) (K:Set T) (nd:∀j t,t∈K→∀i,D j t i≠0)
    (hit:∀j t,t∈K→∀H,HEval v (c j t) H=0 ↔∃z∈projectiveLocus (X j t),‖z‖=1∧Through H z)
    (C:ℕ→T→Vec m) (same:∀j t,t∈K→∀H,HEval v (C j t) H=0 ↔HEval v (scaledRecord v (c j t) (D j t)) H=0)
    (s:Vec m) (lim:TendstoUniformlyOn C (fun _=>s) atTop K) (nz:∃J,HEval v s J≠0) :
    UniformAffineReturn (fun j t=>diagAffine (D j t) '' X j t) K {z|Fin.cons 1 z∈HSupport v s} := by
  apply uniform_from_paths
  intro j jt t mem
  exact actual_affine_return v _ (fun l=>c (j l) (t l)) _ (fun l=>nd _ _ (mem l))
    (fun l=>hit _ _ (mem l)) _ (fun l=>same _ _ (mem l)) s (uniformly_constant_moving lim jt mem) nz
end EAC.ResultI.Return14
end
