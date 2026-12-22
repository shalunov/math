module
public import StrictAssignedScales16
public import WeightedPolarContact16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

open IsLocalRing Pivot15.Gauss Algebra Return14
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
variable {W:Set (Point n)} {R:Point n→Prop}{X:Set (Vec n)}
/-- The original scaled divisor, before any adapted basis, gives the
actual two-wall contact. Works also with rank one on each separate bank. -/
theorem from_raw_valuation (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]Fr D)(inj:Function.Injective f)(π:D)(irr:Irreducible π)(degree:trdeg ℂ D≤2)
    (a b:ℕ)(ap:0<a)(gap:a<b)(fast:Fin n→D)(core:Fin m→D):
    let x:=f∘variableAt (addClosure V)
    (∀i,algebraMap D (Fr D) (fast i)=(algebraMap D _ π)^b*x i)→
    (∀i,algebraMap D (Fr D) (core i)=(algebraMap D _ π)^a*intRow x (B i))→
    (∃i,residue D (fast i)≠0)→(∃i,residue D (core i)≠0)→
    ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (dilation a ∘ core)∪range (dilation b ∘ fast))))→
    ∃h:WeightedContact V,h.onBase:=by
  intro x readF readB hitF hitB rank
  obtain ⟨U,H,S,e,k,g,rt,lt,hit,pr,be,inS,free,test,P,Q⟩:=actual_pole_records hq sf st M B bs fd mini x π irr a b gap fast readF hitF core readB
  obtain ⟨c,ce,mov,live,de⟩:=assign_scales B U H lt S e g be inS free x π irr a b gap test fast readF hitF core readB hitB rank
  obtain ⟨p,pm,ps,pf⟩:=P
  obtain ⟨h,hm,hs,hf⟩:=Q
  letI:Nonempty (Fin p.m):=pm
  letI:Nonempty (Fin h.m):=hm
  exact polar_rows_contact U H rt lt S pr hit a b ap gap p h e g
    (fun i=>inS ⟨i,rfl⟩) (fun i=>by change g i∈Sᶜ;rw [←free];exact ⟨i,rfl⟩) ps hs pf hf f inj π irr degree c ce mov live de
end EAC.ResultI.Weighted15.Block16
end
