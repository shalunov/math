module
public import WeightedLeafArcGerms16
public import WeightedLeafCentres16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
/-- Unconditional old logarithmic leaf of the genuine paired variety: it
is an honest holomorphic curve and embeds the entire old coordinate ring. -/
theorem original_old_leaf (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    ∃(η:ℂ→(OldRing q A→ₐ[ℂ]ℂ))(hol:∀a,AnalyticAt ℂ (fun t=>η t a) 0),
      (∀j,η 0 (cut j)≠0) ∧ (∃c,deriv (fun t=>η t c) 0≠0) ∧ Function.Injective (arcHom η hol) ∧
      (∀j,arcHom η hol (mulRead q A j)≠0) ∧
      (∀j,Mero.D (arcHom η hol (mulRead q A j))=arcHom η hol (mulRead q A j)*Mero.D (arcHom η hol (addRead q A j))):=by
  classical
  letI (m:ℕ):Countable (Rows m k):=inferInstanceAs (Countable (Fin m→Fin k→ℤ))
  letI:Countable (OldTest k):=inferInstanceAs (Countable (Subtype _))
  choose j G nz applyG using fun t:OldTest k=>paired_fibre_open hq sf st A ai kn lo hi t.val.2 t.property.2.2 t.property.1 t.property.2.1
  let Q(t:OldTest k):=aeval (oldPair q A t.val.2∘j t) (G t)
  let guard:J⊕(OldTest k⊕Fin k)→OldRing q A:=Sum.elim cut (Sum.elim Q (mulRead q A))
  have non(i):guard i≠0:=by
    rcases i with c|t|i
    · exact cn _
    · exact nz _
    · intro z;have zz:=congrArg ((oldFieldIn q A).comp (OldRing q A).val) z
      rw [map_zero] at zz;exact genericMon_ne hq sf.1.1 (A i) (Subtype.ext zz)
  letI:Algebra.FiniteType ℂ (OldRing q A):=finite_old A
  obtain ⟨s,sg⟩:=Algebra.FiniteType.out (R:=ℂ) (A:=OldRing q A)
  let z:s→OldRing q A:=Subtype.val
  have gen:Algebra.adjoin ℂ (range z)=⊤:=by simpa [z] using sg
  have deg:=old_degree hq sf.1.1 A lo hi
  obtain ⟨η,go,hol,mv,fix⟩:=choose_log_arc guard non z gen deg (addRead q A) (mulRead q A)
  let φ:=arcHom η hol
  let τ:=η 0
  have tne(i):τ (mulRead q A i)≠0:=go (.inr (.inr i))
  obtain ⟨p,re⟩:=point_of_place hq sf.1.1 A sat τ tne
  have ce:Centred p A φ:=fun i c eq=>(arc_center η hol eq).symm.trans (re i)
  have fv(i):φ (mulRead q A i)≠0:=fun zz=>tne i (arc_center η hol (show φ _=algebraMap ℂ Mero.M 0 by simpa using zz))
  have hlog(i):Mero.D (φ (mulRead q A i))=φ (mulRead q A i)*Mero.D (φ (addRead q A i)):=
    arc_log η hol _ _ (fix.mono (fun t ht=>ht i))
  have upper:FibreUpper p A φ:=by
    intro m B mp mk bi fixed
    let t:OldTest k:=⟨⟨m,B⟩,mp,mk,bi⟩
    apply applyG t (coords (pairMap (B*A) p)) _ Mero.M φ fixed
    have gn:=go (Sum.inr (Sum.inl t));change τ (aeval _ (G t))≠0 at gn
    rw [comp_aeval_apply,aeval_eq_eval] at gn
    have e:(fun i=>τ ((oldPair q A B ∘ j t) i))=coords (pairMap (B*A) p)∘ j t:=funext (fun i=>(re _).trans (old_pair_exact A B p (j t i)))
    exact e ▸ gn
  have moves:=tuple_move_of_move hq sf.1.1 A φ fv (mv.imp (fun c hc=>arc_moves η hol c hc))
  exact ⟨η,hol,fun i=>go (.inl i),mv,faithful_old_arc sf.1.1 hq p A kp deg.le φ ce upper fv hlog moves,fv,hlog⟩
end EAC.ResultI.Weighted15.Leaf16
end
