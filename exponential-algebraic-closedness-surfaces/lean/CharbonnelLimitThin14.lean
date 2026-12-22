module
public import CharbonnelSampling14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {d:ℕ} {ι S:Type}
/-- For arbitrary parameter filters (no definability of the sequence assumed),
a lower Hausdorff/Vietoris limit of nowhere dense members of a single
cut-bounded bank cannot gain interior. Uses separated grids in every dimension. -/
theorem thin_lower_limit {B:S→Set (Space d)} (H:CutPieces B) {p:ι→S} {f:Filter ι} [f.NeBot]
 {Z:Set (Space d)} (hits:∀U,IsOpen U→(Z∩U).Nonempty→∀ᶠ j in f,(B (p j)∩U).Nonempty)
 (thin:∀ᶠ j in f,IsNowhereDense (B (p j))) : interior Z=∅ := by
 classical
 by_contra! good
 cases d with
 | zero=>
    obtain ⟨z,hz⟩:=good
    obtain ⟨j,t,⟨w,hw,_⟩⟩:=(thin.and (hits univ isOpen_univ ⟨z,interior_subset hz,mem_univ _⟩)).exists
    have cl:IsClosed (B (p j)):=isClosed_discrete _
    have t':=cl.isNowhereDense_iff.mp t
    rw [(isOpen_discrete _).interior_eq] at t'
    rw [t'] at hw;exact hw
 | succ n=>
    obtain ⟨K,cap⟩:=Grid.face_budget H
    let M:=K*((n+1)*(2^(n+1)*2^(n+1)))
    let N:=M+1
    obtain ⟨j,l,u,apart,hit,av⟩:=Grid.sampling hits thin good N
    have bd:=Grid.packed l u (cap (p j)) apart hit av
    have bound:N*N^n≤M*N^n:=by
       calc
        N*N^n=N^(n+1):=by ring
        _ ≤ _:=bd
        _ = M*N^n:=by dsimp [M];ring
    have pos:0<N^n:=pow_pos (Nat.succ_pos _) _
    have bad:=le_of_mul_le_mul_right bound pos
    exact (Nat.not_succ_le_self M) bad

/-- In particular, a genuine compact set obtained in the extended Hausdorff
metric from arbitrarily selected members of a fixed thin bank is thin. -/
theorem thin_hausdorff {B:S→Set (Space d)} (H:CutPieces B) {p:ι→S} {f:Filter ι} [f.NeBot]
 {Z:Set (Space d)} (cp:IsCompact Z)
 (dist:Tendsto (fun i=>hausdorffEDist (B (p i)) Z) f (𝓝 0))
 (thin:∀ᶠ j in f,IsNowhereDense (B (p j))) : IsNowhereDense Z :=
 cp.isClosed.isNowhereDense_iff.mpr (thin_lower_limit H (Many14.approaches_of_hausdorff cp dist).2 thin)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
