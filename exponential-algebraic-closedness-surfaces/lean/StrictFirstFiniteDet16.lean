module
public import StrictFirstPhysicalReadout16
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Algebra Polynomial Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k N:ℕ}{V:Set (Point n)}(sf:Surface V)(w:WeightedContact V)(base:w.onBase)(c:ℂ)(B:Rows k n)[(coordIdeal (addClosure V)).IsPrime]
local notation "J" => Jfield V
local notation "𝔽" => (pencilField (axes w) c)
include sf base
theorem finite_det (δ:Derivation 𝔽 J J)(unit:δ (axes w 2)=1)
    (p:LaurentRing J k)(off:Row k)(C:Fin N→LaurentRing J k)
    (identity:p=single off 1*det (fun i (j:Fin N)=>columnJet δ (δ ∘ originalArg (addClosure V) B) (C i) j.val)):
    ∃h:Ring w,h≠0 ∧∀j:Family w c,j.2.η 0 h≠0→
      readL w c B p j=tagMap w c B j (.ofAdd off)*det (ordinaryWronskian Mero.D fun i=>readL w c B (C i) j):=by
  let σ:Family w c→Ring w→+*Mero.M:=sigmaMap w c
  let P:(x:J)→Display (S:=Ring w) (physicalMap (CoordRing (addClosure V))).toRingHom x:=Qread w
  let a:Row k→+J:=originalArg (addClosure V) B
  have ok:=geometric_derivative sf w base c δ unit
  have one:=spec_one (S:=Ring w) (E:=Mero.M) (K:=J) (g:=(physicalMap (CoordRing (addClosure V))).toRingHom) σ P (physicalMap_inj (CoordRing (addClosure V)))
  let engine:=@placed_wronskian (Ring w) J Mero.M inferInstance inferInstance inferInstance inferInstance (Family w c) k σ (physicalMap (CoordRing (addClosure V))).toRingHom P (physicalMap_inj (CoordRing (addClosure V))) (tagMap w c B) 𝔽 inferInstance inferInstance inferInstance δ (fun _=>Mero.D) (fun _=>1)
  have until_rows:=engine ok (fun r=>a r)
  have wr:=until_rows (fun r=>by exact log_read w c B r) (axes w 2) p off C identity
  apply center_cut w c
  filter_upwards [wr,slice_free w c,one] with j d free v
  have eq:Spread.spec σ P j (δ (axes w 2))=1:=(congrArg (Spread.spec σ P j) unit).trans v
  exact (d free).trans (by rw [eq,one_pow,mul_one])
end EAC.ResultI.Weighted15.Leaf16.First
end




