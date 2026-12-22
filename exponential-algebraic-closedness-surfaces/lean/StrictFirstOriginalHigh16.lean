module
public import StrictFirstDeepJet16
public import StrictFirstPhysicalReadout16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}
def LargeJet (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)(Q:LaurentRing (Jfield V) k):Prop:=
  ∃N:ℕ,0<N ∧ ∃J:Fin N≃↥Q.coeff.support,∃h g₀:Ring w,h≠0 ∧ g₀≠0 ∧∃m:ℕ,∃marks:Fin m→Ring w×Ring w,
    ∀j:Family w c,j.2.η 0 h≠0→∀T:ℝ,1≤T→1/T≤‖j.2.η 0 g₀‖→(∀i,‖j.2.η 0 (marks i).1‖≤T ∧ ‖j.2.η 0 (marks i).2‖≤T)→
    let f:=j.2.value (g:=(physicalMap (CoordRing (addClosure V))).toRingHom) (Qread w) B Q
    let u:=fun r:Fin N=>j.2.η 0 (regRow _ (rowBlock B (J r).val))
    AnalyticAt ℂ f 0 ∧∃i₀:Fin N,(∀i,(u i).re≤(u i₀).re) ∧ ∃i:Fin N,
      1/(2*((N:ℝ)^2+1)*(T^(m+2))^2)<‖iteratedDeriv i.val (fun s=>(Real.exp (-(u i₀).re):ℂ)*f s) 0‖
theorem original_high (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(c:ℂ)(B:Rows k n)[(coordIdeal (addClosure V)).IsPrime]
    {F:Type}[Field F][Algebra F (Jfield V)] (δ:Derivation F (Jfield V) (Jfield V))
    (D:Derivation F (LF (Jfield V) k) (LF (Jfield V) k))
    (ok:∀p,CorrectAt (sigmaMap w c) (Qread w) δ (fun _=>Mero.D) (fun _=>1) p)(de:∀p,D (liftL p)=liftL (twisted δ (weight δ (originalArg (addClosure V) B)) p))
    (co:∀z:LF (Jfield V) k,D z=0→∃f:F,z=algebraMap _ _ f)
    (Q:LaurentRing (Jfield V) k)(nz:Q≠0):LargeJet w c B Q:=by
  let a:=originalArg (addClosure V) B
  obtain ⟨N,pos,J,ne⟩:=first_minor a δ D de co Q nz
  refine ⟨N,pos,J,?_⟩
  let σ:Family w c→Ring w→+*Mero.M:=sigmaMap w c
  let P:(x:Jfield V)→Display (S:=Ring w) (physicalMap (CoordRing (addClosure V))).toRingHom x:=Qread w
  let eng:=@plain_rows (Jfield V) (Ring w) Mero.M F (Family w c) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance σ (physicalMap (CoordRing (addClosure V))).toRingHom P (physicalMap_inj (CoordRing (addClosure V))) δ (fun _=>Mero.D)
  have eng₂:=@eng ok k N a Q J (tagMap w c B)
  have eq:=eng₂ (fun r=>by exact log_read w c B r)
  exact @deep_jet n k V w inferInstance c (Jfield V) inferInstance (physicalMap (CoordRing (addClosure V))).toRingHom P B Q (physicalMap_inj (CoordRing (addClosure V))) N pos J (jetMatrix δ a Q J) ne eq
end EAC.ResultI.Weighted15.Leaf16.First
end



