module
public import WeightedLeafOriginalArc16
public import WeightedLeafFuture16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def arcExp {S:Type}[CommRing S][Algebra ℂ S](η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a,AnalyticAt ℂ (fun t=>η t a) 0)(c:S):Mero.M:=
  Mero.germ (fun t=>Complex.exp (η t c)) (hol c).cexp.meromorphicAt
theorem arcExp_ne {S:Type}[CommRing S][Algebra ℂ S](η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a,AnalyticAt ℂ (fun t=>η t a) 0)(c:S):arcExp η hol c≠0:=by
  intro h;have e:(fun t=>Complex.exp (η t c))=ᶠ[𝓝[≠] (0:ℂ)] (fun _=>0):=Mero.eq_germ.mp (congrArg Subtype.val h)
  obtain ⟨t,ht⟩:=e.exists;exact Complex.exp_ne_zero _ ht
theorem arcExp_diff {S:Type}[CommRing S][Algebra ℂ S](η:ℂ→(S→ₐ[ℂ]ℂ))(hol:∀a,AnalyticAt ℂ (fun t=>η t a) 0)(c:S):
    Mero.D (arcExp η hol c)=arcExp η hol c*Mero.D (arcHom η hol c):=by
  apply Subtype.ext;apply Mero.eq_germ.mpr
  exact ((hol c).eventually_analyticAt.mono fun t ht=>ht.differentiableAt.hasDerivAt.cexp.deriv).filter_mono nhdsWithin_le_nhds
theorem actual_future_block (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    ∃(η:ℂ→(OldRing q A→ₐ[ℂ]ℂ))(hol:∀a,AnalyticAt ℂ (fun t=>η t a) 0)(L:IntermediateField ℂ Mero.M),
      (∀j,η 0 (cut j)≠0) ∧ Function.Injective (arcHom η hol) ∧(∀a,arcHom η hol a∈L) ∧
      trdeg ℂ L=(k+1:ℕ) ∧ AlgebraicIndependent L (fun j:Fin b=>arcExp η hol (rowSlot q A (U (Fin.natAdd k j)))):=by
  obtain ⟨η,hol,good,_,inj,nz,log⟩:=original_old_leaf hq sf st A ai sat kp kn lo hi cut cn
  let y(j:Fin b):=arcExp η hol (rowSlot q A (U (Fin.natAdd k j)))
  have de:=old_degree hq sf.1.1 A lo hi
  obtain ⟨L,inc,e,ind⟩:=future_independent hq sf A U rank (by simpa only [Nat.cast_add,Nat.cast_one] using de.le) kp
    (arcHom η hol) inj y (Fin.addCases (fun i=>by rw [Fin.append_left];exact nz i) (fun j=>by rw [Fin.append_right];exact arcExp_ne η hol (rowSlot q A (U (Fin.natAdd k j)))))
    (Fin.addCases (fun i=>by rw [Fin.append_left,left];exact log i) (fun j=>by rw [Fin.append_right];exact arcExp_diff η hol (rowSlot q A (U (Fin.natAdd k j)))))
  exact ⟨η,hol,L,good,inj,inc,e.trans de,ind⟩
end EAC.ResultI.Weighted15.Leaf16
end
