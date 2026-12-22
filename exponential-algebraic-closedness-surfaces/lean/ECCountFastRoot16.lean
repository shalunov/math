module
public import ECCountSlowRoot16
public import ECCountPlaceFraction16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem original_after_fast (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)
    (C:Rows m n)(D:Rows n m)(split:B*A+D*C=1)(p:Point n)(tor:Torus p.2)
    (ψ:baseRing q A→ₐ[ℂ]ℂ)(base:∀i,ψ (ringSlot q A (.inl i))=p.1 i)
    (slow:∀i,ψ (ringSlot q A (.inr i))=monMap A p.2 i)(f:LaurentOver (baseRing q A) m)
    (gen:(fiberIdeal hq hc A C).map (mapRingHom (RowZ m) ψ.toRingHom)=
      Ideal.span {mapRingHom _ ψ.toRingHom f})
    (root:targetMap _ ψ (monMap C p.2) (mon_torus C tor) f=0):p∈V:=by
  let y:=monMap C p.2
  have hy:Torus y:=mon_torus C tor
  let α:=sourceMap hq hc A C
  obtain ⟨φ,read⟩:=evaluate_cut hq hc A C ψ y hy f gen root
  have test (v:LaurentOver (baseRing q A) m):Matched φ (α v) (targetMap A ψ y hy v):=by
    rw [←read]
    exact matched_reg φ (α.rangeRestrict v)
  have old (v:baseRing q A):Matched φ v.val (ψ v):=by
    simpa only [α,source_base,target_base] using test (single 0 v)
  have fast (j:Fin m):Matched φ (genericMon q (C j)) (y j):=by
    simpa only [α,source_row,target_row] using test (single (standardUnit j) 1)
  apply mem_of_matched hq hc φ p tor
  rintro (i|i)
  · change Matched φ _ (p.1 i)
    rw [←base i]
    exact old (ringSlot q A (.inl i))
  · change Matched φ (genericCoord q (.inr i)) (p.2 i)
    rw [generic_split hq hc A B C D split,genericMon_comp hq hc A B,genericMon_comp hq hc C D]
    have pe:p.2=monMap B (monMap A p.2)*monMap D y:=by
      rw [←mon_comp B A tor,show monMap D y=monMap (D*C) p.2 from (mon_comp D C tor).symm,←mon_plus _ _ tor,split,mon_one]
    rw [show p.2 i=(monMap B (monMap A p.2)) i*(monMap D y) i from congrFun pe i]
    apply Matched.mul
    · apply matched_prod;intro j
      apply Matched.zpow _ (genericMon_ne hq hc _) ((mon_torus A tor) j)
      exact slow j ▸ old (ringSlot q A (.inr j))
    · exact matched_prod φ (fun j=>(fast j).zpow φ (genericMon_ne hq hc _) (hy j) _)

end EAC.ResultI.Weighted15.Block16
end

