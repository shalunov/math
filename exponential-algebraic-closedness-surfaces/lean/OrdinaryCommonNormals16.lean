module
public import OrdinaryPositiveDisplaced16
public import OrdinaryClosedPieces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Toric16.General16 Normal14
variable {n d:ℕ} {W:Set (Point n)}
def projected (A:Rows 2 n)(B:Rows d n)(j:Branch d n):Branch n 2:=(realRows A).comp (normalMap B j)
theorem read_quotient (A:Rows 2 n)(B:Rows d n)(j:Branch d n)(x:WeightCone n):
    quotientMap B j (rowMap (A 0)) (rowMap (A 1)) x=(projected A B j x 0, projected A B j x 1):=by
  rw [quotientMap_apply,rowMap_at,rowMap_at];exact Prod.ext (realRows_coord ..).symm (realRows_coord ..).symm
theorem chosen_projected (A:Rows 2 n)(B:Rows d n)(j:Branch d n)(hj:j.range=(realRows A).ker):
    projected A B j=realRows A:=by
  apply LinearMap.ext;intro x;change realRows A (x-j (realRows B x))=_
  have z:j (realRows B x)∈(realRows A).ker:=hj ▸ ⟨_,rfl⟩
  rw [map_sub,show realRows A (j (realRows B x))=0 from z,sub_zero]
theorem projected_kernel (L:Layout W d)(A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    {j:Branch d n}(jf:j∈L.jets): (projected A L.frame j).ker=j.range:=by
  ext x;constructor
  · intro h;let u:=x-j (realRows L.frame x)
    have hu:u∈k.range:=by rw [kp];exact h
    obtain ⟨q,eq⟩:=hu
    have h0:realRows L.frame u=0:=by dsimp only [u];rw [map_sub,L.onto j jf,sub_self]
    have q0:q=0:=by simpa only [←eq,L.onto k kf] using h0
    have u0:u=0:=eq.symm.trans (q0 ▸ k.map_zero)
    exact ⟨realRows L.frame x,(sub_eq_zero.mp u0).symm⟩
  · rintro ⟨v,rfl⟩
    change realRows A (j v-j (realRows L.frame (j v)))=0
    rw [L.onto j jf,sub_self,map_zero]
theorem quotient_kernel (L:Layout W d)(A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    {j:Branch d n}(jf:j∈L.jets): (quotientMap L.frame j (rowMap (A 0)) (rowMap (A 1))).ker=j.range:=by
  rw [←projected_kernel L A kf kp jf]
  ext x;change (quotientMap _ _ _ _ x=(0,0)) ↔ projected _ _ _ x=0
  rw [read_quotient];constructor
  · intro h;funext i;fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro h;rw [h];rfl
theorem factor_projected (L:Layout W d)(A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    {j:Branch d n}(jf:j∈L.jets): ∃(N:Rows 2 n),Indep N ∧ j.range=(realRows N).ker ∧
    ∃T:Branch 2 2, Function.Injective T ∧ projected A L.frame j=T.comp (realRows N):=by
  obtain ⟨N,ni,p⟩:=L.integralPlane j jf
  let Q:=projected A L.frame j
  have ke:Q.ker=(realRows N).ker:=(projected_kernel L A kf kp jf).trans p
  obtain ⟨S,ss⟩:=(realRows N).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (real_rank N ni))
  have right (v):realRows N (S v)=v:=LinearMap.congr_fun ss v
  refine ⟨N,ni,p,Q.comp S,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr;intro v hv
    have sv:S v∈(realRows N).ker:=ke ▸ (show S v∈Q.ker from hv)
    exact (right v).symm.trans sv
  · apply LinearMap.ext;intro x;change Q x=Q (S (realRows N x))
    apply sub_eq_zero.mp;rw [←map_sub];change _∈Q.ker;rw [ke]
    change realRows N (x-S (realRows N x))=0;rw [map_sub,right,sub_self]
end EAC.ResultI.StrictCone.Newton16
end
