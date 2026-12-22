module
public import WeightedOriginalDilation16
@[expose] public section
noncomputable section
open Set Polynomial Algebra Cardinal IsLocalRing
open scoped Classical
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15 Weighted15.Fan Return14
variable {n:ℕ} {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
theorem polar_rows_contact {V:Set (Point n)}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)
    (π:D)(irr:Irreducible π)(deg:trdeg ℂ D≤2)(c:Fin n→D):
    let w:=fun i=>if i∈slow then a else b
    (∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D _ π)^w i*linearRows U (f∘variableAt _) i)→
    (∃i,IsLocalRing.residue D (c (e i))≠0)→(∃i,IsLocalRing.residue D (c (g i))≠0)→
    let z:=fun i=>coeffMap D (IsLocalRing.residue D (c i))*fibreVar D^(w i)
    ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e)∪range (z∘g))))→
    ∃h:WeightedContact V,h.onBase:=by
  intro w rep xs ys z rank
  let v:=changeTime f π∘physicalCoordinates (addClosure V) U w
  let R:=ScaledChart ℂ v;let O:=DivRing D
  obtain ⟨p,pi,clock,ev⟩:=dilation_lift (addClosure V) f U w π c rep
  obtain ⟨dv,_,uniform⟩:=gauss_DVR D π irr
  letI:IsDiscreteValuationRing O:=dv
  let φ:R→ₐ[ℂ]O:=(IsScalarTower.toAlgHom ℂ D[X] O).comp p
  have inj:Function.Injective φ:=(FaithfulSMul.algebraMap_injective D[X] O).comp pi
  have time:Irreducible (φ (chartGen v none)):=by change Irreducible (algebraMap D[X] O (p _));rwa [clock]
  let v0:=fun i=>IsLocalRing.residue O (φ (chartGen v (some i)))
  have eq (i):v0 i=z i:=by
    change algebraMap D[X] (cut D).ResidueField (p (chartGen v (some i)))=_
    rw [ev,map_mul,map_pow];exact congrArg (·*fibreVar D^(w i)) (coeffMap_res (D:=D) (c i)).symm
  have pos (i):0<w i:=by dsimp only [w];split;exact ap;exact ap.trans gap
  apply physical_valuation_contact U H right left slow proper inh a b ap gap P B e g aSlow bFast sa sb sp sq
    (changeTime f π) (changeTime_inj f fi π irr.ne_zero) φ inj time (rank_bound (D:=D) (B:=R) p pi deg)
    (fun i=>IsLocalRing.residue D (c i)) (fibreAlg (D:=D)) (fibre_inj D)
  · intro i;exact (eq i).trans (fibreAlg_monomial _ _).symm
  · obtain ⟨i,ne⟩:=xs;refine ⟨i,?_⟩;change Transcendental ℂ (v0 (e i));rw [eq];exact nonconstant_dilation (pos (e i)) _ ne
  · obtain ⟨i,ne⟩:=ys;refine ⟨i,?_⟩;change Transcendental ℂ (v0 (g i));rw [eq];exact nonconstant_dilation (pos (g i)) _ ne
  · change (2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (v0∘e)∪range (v0∘g)));rwa [funext eq]
end EAC.ResultI.Pivot15.Gauss
end
