module
public import OrdinaryPhaseFrames16
public import StrictArbitraryBlade16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16.GeneralBlade
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Weighted15 Density
variable {p n d e b:ℕ} {W:Set (Point n)} {L:Layout W d}
abbrev PairIx (p:ℕ):=Fin p × Fin p
def detEntry (r:Fin b→Normal14.BP p)(g:Vec ((b+1)+1)→Vec p)(u:Vec ((b+1)+1))(s:PairIx p):ℂ:=
  polyDet (doubleBank s.1 s.2 r) g u
def normalDet (T:Branch p 2)(r:Fin b→Normal14.BP p)(g:Vec ((b+1)+1)→Vec p)(u:Vec ((b+1)+1)):ℂ:=
  polyDet (pairBank (Fan.linearPoly (normalRow T 0)) (Fan.linearPoly (normalRow T 1)) r) g u
theorem normal_det_sum (A:Rows 2 n)(B:Rows d n)(j:Branch d n)(R:Branch p n)(r:Fin b→Normal14.BP p)
    (g:Vec ((b+1)+1)→Vec p)(u:Vec ((b+1)+1))(ag:AnalyticAt ℂ g u):
    (∑s:PairIx p,(stripBlade B j (rowMap (A 0)) (rowMap (A 1)) (column R s.1) (column R s.2):ℂ)*detEntry r g u s)=
      2*normalDet ((projected A B j).comp R) r g u:=by
  simp only [Fintype.sum_prod_type,←blade_axis,detEntry]
  exact blades_expand _ _ r g u ag
def chartAction (C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(z:Rate n)(ε:ℝ)(r q:Fin b→Normal14.BP p)(g:Vec ((b+1)+1)→Vec p)(u:Vec ((b+1)+1)):ℂ:=
  ∑s:PairIx p,∑t:PairIx p,(C.smoothHard (rowMap (A 0)) (rowMap (A 1)) (column R t.1) (column R t.2) (column R s.1) (column R s.2) ε z:ℂ)*detEntry r g u s * conj (detEntry q g u t)
/-- Exact polarized Cauchy–Binet identity on every genuine holomorphic chart.
The factor four records ordered real normal slots on both sides. -/
theorem chartAction_sum (C:Catalogue L)(m:Model W e)(A:Rows 2 n)(R:Branch p n)(z:Rate n){ε:ℝ}(ep:0<ε)
    (r q:Fin b→Normal14.BP p)(g:Vec ((b+1)+1)→Vec p)(u:Vec ((b+1)+1))(ag:AnalyticAt ℂ g u):
    chartAction C A R z ε r q g u=4*∑i:Occupied C.occ,(C.coefficient i (commonQ C A i) ε z:ℂ)*
    normalDet ((projected A L.frame i.val.2.val).comp R) r g u *conj (normalDet ((projected A L.frame i.val.2.val).comp R) q g u):=by
  let c:=fun i:Occupied C.occ=>(C.coefficient i (commonQ C A i) ε z:ℂ)
  let H:=fun (i:Occupied C.occ)(s:PairIx p)=>(stripBlade L.frame i.val.2.val (rowMap (A 0)) (rowMap (A 1)) (column R s.1) (column R s.2):ℂ)
  let U:=fun (i:Occupied C.occ) s=>H i s*detEntry r g u s
  let V:=fun (i:Occupied C.occ) s=>conj (H i s*detEntry q g u s)
  have eq (s t:PairIx p): (C.smoothHard (rowMap (A 0)) (rowMap (A 1)) (column R t.1) (column R t.2) (column R s.1) (column R s.2) ε z:ℂ)*detEntry r g u s*conj (detEntry q g u t)=∑i,c i*U i s*V i t:=by
    rw [C.smoothHard_eq m _ _ _ _ _ _ ep];push_cast;rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    dsimp [c,U,V,H,pieceBlade,commonQ];push_cast;simp only [map_mul,Complex.conj_ofReal];ring
  unfold chartAction;simp only [eq]
  calc _ = ∑i:Occupied C.occ,∑s:PairIx p,∑t:PairIx p,c i*U i s*V i t:=by
             apply Eq.trans (Finset.sum_congr rfl fun _ _=>Finset.sum_comm);exact Finset.sum_comm
       _ = _:=by
         rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
         have hr:(∑s,U i s)=2*normalDet ((projected A L.frame i.val.2.val).comp R) r g u:=normal_det_sum A L.frame i.val.2.val R r g u ag 
         have hq:(∑s,V i s)=conj (2*normalDet ((projected A L.frame i.val.2.val).comp R) q g u):=by
           have h:=normal_det_sum A L.frame i.val.2.val R q g u ag
           rw [←h,map_sum]
         simp only [←Finset.mul_sum,←Finset.sum_mul,hr,hq,map_mul,map_ofNat];dsimp [c];ring
end EAC.ResultI.StrictCone.Newton16.GeneralBlade
end

