module
public import ECCountSourcedSheet16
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
theorem sourced_raw_valuation (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {guard:(Coord n→ℂ)→ℂ}(hp:Principal V R guard)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]Fr D)(inj:Function.Injective f)(π:D)(irr:Irreducible π)(degree:trdeg ℂ D≤2)
    (a b:ℕ)(ap:0<a)(gap:a<b)(fast:Fin n→D)(core:Fin m→D):
    let x:=f∘variableAt (addClosure V)
    (∀i,algebraMap D (Fr D) (fast i)=(algebraMap D _ π)^b*x i)→
    (∀i,algebraMap D (Fr D) (core i)=(algebraMap D _ π)^a*intRow x (B i))→
    (∃i,residue D (fast i)≠0)→(∃i,residue D (core i)≠0)→
    ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (dilation a ∘ core)∪range (dilation b ∘ fast))))→
    SourcedContact V R:=by
  intro x readF readB hitF hitB rank
  obtain ⟨U,H,S,e,k,g,rt,lt,hit,pr,be,inS,free,test,P,Q⟩:=actual_pole_records hq sf st M B bs fd mini x π irr a b gap fast readF hitF core readB
  let η:=sortSet S
  have ses:range (leftPick η)=S:=left_sort S
  obtain ⟨i,ei⟩:=restrict_labels (leftPick η) e (ses.symm ▸ inS)
  have left:selectRows (i.trans (leftPick η))*U=B:=ei ▸ be
  haveI:Nonempty S:=nonempty_coe_sort.mpr hit
  have kp:0<Fintype.card S:=Fintype.card_pos
  obtain ⟨j,hj⟩:=Set.nonempty_compl.mpr pr
  haveI:Nonempty ↥(Sᶜ:Set (Fin n)):=⟨⟨j,hj⟩⟩
  have fp:0<Fintype.card ↥(Sᶜ:Set (Fin n)):=Fintype.card_pos
  have ds:=split_counts η
  have kn:Fintype.card S<n:=by omega
  have pair:=sourced_printed_pair hq sf st M U H rt lt η kp kn i (left ▸ fd) mini hp
  dsimp only at pair
  rw [ei,ses] at pair
  obtain ⟨p,h,⟨pm,ps,pf⟩,⟨hm,hs,hf⟩,saved⟩:=pair
  let j:=rightPick η
  have gj:range j=Sᶜ:=(right_comp η).trans (congrArg (fun s:Set (Fin n)=>sᶜ) ses)
  obtain ⟨c,ce,mov,live,de⟩:=assign_scales B U H lt S e j be inS gj x π irr a b gap test fast readF hitF core readB hitB rank
  letI:Nonempty (Fin p.m):=pm
  letI:Nonempty (Fin h.m):=hm
  exact sourced_polar_rows_contact U H rt lt S pr hit a b ap gap p h saved e j
    (fun i=>inS ⟨i,rfl⟩) (fun i=>gj.subset ⟨i,rfl⟩) ps hs pf hf f inj π irr degree c ce mov live de
end EAC.ResultI.Weighted15.Block16
end

