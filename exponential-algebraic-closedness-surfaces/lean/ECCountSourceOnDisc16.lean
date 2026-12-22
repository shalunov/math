module
public import ECCountProperMinorCut16
public import ECCountTrueWallValues16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem source_on_graph (hq:Generic V q)(hc:ClosedG V)(w:WeightedContact V)(A:Rows k n)(E:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:E*A+D*C=1)(B:DifferentialLeaf (OldRing q A))(e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A)
    (comm:∀a:OldRing q A,e (fracIn a)=a.val)(g:LaurentOver (baseRing q A) m)(p:MvPolynomial (Coord n) ℂ):
    let z:=fun i=>rowSlot q A (C i)
    let G:=clockMap (leafChange B e (includeCoeffs q A m g))
    let H:=clockMap (leafChange B e (aeval (inverseCoordinates q A E D) p))
    ∃cut:Polynomial (OldRing q A),cut≠0 ∧∃f:Presentation n k,
      (∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A η x→cut.eval₂ η.toRingHom t=ambientRead A f t x) ∧
      ∀(t:ℂ)(x:Vec 2)(j:Fin 2)(T:ℝ),0<T→∀(F:Vec 2→ℂ)(M:GraphDisc w A q t x j T F),
        fixedMark w A f t x≠0→
        OldArc.valF B z G M.p 0=physicalCut A C g (graph (restored w t x)) ∧
        OldArc.valF B z H M.p 0=eval (coords (graph (restored w t x))) p:=by
  intro z G H
  obtain ⟨cut,cn,eq⟩:=source_pair_values hq hc A E C D split B e comm g p
  obtain ⟨f,read⟩:=old_mark_rep A cut
  refine ⟨cut,cn,f,read,?_⟩
  intro t x j T tp F M nz
  have disk:(0:ℂ)∈ball 0 (1/(16*T^3)):=by rw [mem_ball,dist_self];positivity
  have fit: Fits A (M.p.η 0) (restored w t x):=by
    have ft: Fits A (M.p.η 0) (restored w t (M.h 0)):=(M.onDisc 0 disk).2.2.2.2.2.2.1
    simpa only [M.origin] using ft
  apply eq M.p 0 (restored w t x)
  · change cut.eval₂ (M.p.η 0).toRingHom M.p.clock≠0
    rw [M.clock,read _ _ _ fit];exact nz
  · intro i;rcases i with i|i
    · exact fit (.inl (.inl i))
    · exact fit (.inl (.inr i))
  · exact fun j=>fit (.inr (.inl (C j)))
end EAC.ResultI.Weighted15.Block16
end
