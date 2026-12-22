module
public import WeightedLeafClockBank16
@[expose] public section
noncomputable section
open Set Matrix Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_clock_bank (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧
      Both B (fun j:Fin b=>rowSlot q A (U (Fin.natAdd k j))):=by
  obtain ⟨B,gn,ind⟩:=old_differential_leaf hq sf st A ai sat kp kn lo hi U rank left cut cn
  exact ⟨B,gn,clock_bank B _ ind⟩
end EAC.ResultI.Weighted15.Leaf16.Clock
end
