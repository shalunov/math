module
public import StrictPrintedPitchData16
public import WeightedFixedSliceRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Finset Filter Topology Algebra MvPolynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{n k m b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}
def rowsFor (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m):Finset (Row n):=
  univ.image A ∪ f.coeff.support.image (fun a=>rowProd a C)
theorem pitch_form {l:ℕ}(H:Rows l n){A:Rows k n}{C:Rows m n}(f:LaurentOver (baseRing q A) m)
    (full:∀a∈rowsFor A C f,∃i,H i=a):∃P:Form l 3 n,∀(F:Vec 3→Vec n)(y:Vec n)(z:Vec 3),
      value F H (Fin.castAdd l) (Fin.natAdd l) (pitchSlots H y) z P=physicalCut A C f (EAC.graph (F z)):=by
  classical
  have left(i:Fin k):∃j,H j=A i:=full _ (Finset.mem_union_left _ (mem_image_of_mem A (mem_univ i)))
  have right(a:↥f.coeff.support):∃j,H j=rowProd a.val C:=full _ (Finset.mem_union_right _ (mem_image_of_mem _ a.property))
  choose iA aa using left;choose iC cc using right
  exact ⟨printCut A C f iA iC,printCut_read H A C f iA iC aa cc⟩
theorem pair_pitch {A:Rows k n}{C:Rows m n}(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m):
    ∃l:ℕ,∃H:Rows l n,∃F G:Form l 3 n,
    ∀(v:Vec 3→Vec n)(y:Vec n)(z:Vec 3),
       value v H (Fin.castAdd l) (Fin.natAdd l) (pitchSlots H y) z F=physicalCut (noneRows n) A f (EAC.graph (v z)) ∧
       value v H (Fin.castAdd l) (Fin.natAdd l) (pitchSlots H y) z G=physicalCut A C g (EAC.graph (v z)):=by
  classical
  let I:=rowsFor (noneRows n) A f ∪ rowsFor A C g
  let e:Fin I.card≃↥I:=(Fintype.equivFinOfCardEq (by simp)).symm
  let H:Rows I.card n:=fun i=>(e i).val
  have all(a)(ha:a∈I):∃i,H i=a:=⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩
  obtain ⟨F,fr⟩:=pitch_form (C:=A) H f (fun a ha=>all a (Finset.mem_union_left _ ha))
  obtain ⟨G,gr⟩:=pitch_form (C:=C) H g (fun a ha=>all a (Finset.mem_union_right _ ha))
  exact ⟨I.card,H,F,G,fun v y z=>⟨fr v y z,gr v y z⟩⟩
end EAC.ResultI.Weighted15.Block16
end
