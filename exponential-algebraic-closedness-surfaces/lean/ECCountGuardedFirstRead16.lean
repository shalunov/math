module
public import StrictFirstActualValues16
public import ECCountPriorFirstStage16
@[expose] public section
noncomputable section
set_option maxHeartbeats 350000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Spread Block16
variable {n k:ℕ}{V:Set (Point n)}{w:WeightedContact V}[(coordIdeal (addClosure V)).IsPrime]
def placeLeg (η:Ring w→ₐ[ℂ]ℂ)(B:Rows k n)(u:Vec n):LaurentOver (Ring w) k→+*ℂ:=
  (leg (L:=ℂ) (monMap B (expo u)) (mon_torus B (expo_torus u))).toRingHom.comp (mapRingHom _ η.toRingHom)
theorem read_mapped (w:WeightedContact V)(B:Rows k n)(T:LaurentOver (Ring w) k):
    ∃h:Ring w,h≠0∧∀{z:Vec 3}{c:ℂ}(j:PlaneArc w c z),j.η 0 h≠0→
    j.value (sourceDisplay (CoordRing (addClosure V))) B (AddMonoidAlgebra.mapRingHom (RowZ k) (physicalMap (CoordRing (addClosure V))).toRingHom T) 0=placeLeg (j.η 0) B (jointPhysical w z) T:=by
  let S:=CoordRing (addClosure V)
  let φ:Ring w→+*TF S:=(physicalMap S).toRingHom
  let Q:=sourceDisplay (CoordRing (addClosure V))
  let h:=∏a∈T.coeff.support,(Q (φ (T.coeff a))).den
  refine ⟨h,Finset.prod_ne_zero_iff.mpr (fun i _=>(Q _).den_ne),?_⟩
  intro z c j live
  have each(a:Row k)(ha:a∈T.coeff.support):j.η 0 (Q (φ (T.coeff a))).den≠0:=by
    have eq:j.η 0 h=∏a∈T.coeff.support,j.η 0 (Q (φ (T.coeff a))).den:=map_prod ..
    exact Finset.prod_ne_zero_iff.mp (eq ▸ live) a ha
  have supp:(mapRingHom (RowZ k) φ T).coeff.support=T.coeff.support:=by
    ext i;simp only [Finsupp.mem_support_iff,coeff_mapRingHom];exact not_congr (map_eq_zero_iff φ (physicalMap_inj S))
  change ∑a∈(mapRingHom _ φ T).coeff.support,(Q ((mapRingHom _ φ T).coeff a)).read _*_=_
  rw [supp]
  conv_rhs=>rw [←sum_coeff_single T]
  change _=placeLeg (j.η 0) B (jointPhysical w z) (∑i∈T.coeff.support,single i (T.coeff i))
  rw [map_sum];apply Finset.sum_congr rfl;intro a ha
  have cq:((Q (φ (T.coeff a))).read (j.η 0).toRingHom)=j.η 0 (T.coeff a):=by
    have rr:=(Q (φ (T.coeff a))).same (physicalMap_inj S) (Display.reg φ (T.coeff a)) (j.η 0).toRingHom (each _ ha) (by simp [Display.good,Display.reg])
    change ((Q (φ (T.coeff a))).read _)=(j.η 0).toRingHom (T.coeff a)
    simpa only [Display.reg,Display.read,map_one,div_one] using rr
  change (Q (φ (T.coeff a))).read _*_= _;rw [cq]
  have ce:= (tag_physical j B a).eq_of_nhds;rw [line_zero] at ce
  change _=leg _ _ (mapRingHom _ (j.η 0).toRingHom (single a (T.coeff a)))
  rw [mapRingHom_single];change _=AddMonoidAlgebra.lift ℂ ℂ _ (rowEvaluation (monMap B (expo (jointPhysical w z))) _) (single a _)
  rw [lift_single,Algebra.smul_def];change _=(j.η 0 (T.coeff a))*_
  congr 1
  rw [ce];change Complex.exp (lin (rowBlock B a) (jointPhysical w z))=chi a (monMap B (expo (jointPhysical w z)))
  rw [←chi_expo];exact congrFun (mon_comp (fun _:Fin 1=>a) B (expo_torus _)) 0
end EAC.ResultI.Weighted15.Leaf16.First
end
