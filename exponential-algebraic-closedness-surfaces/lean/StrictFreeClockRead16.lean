module
public import StrictOldPlaceOnDisc16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter Topology Polynomial Algebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative Clock StrictCone StrictCone.Freeze15 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def freePoly (w:WeightedContact V)(A:Rows k n)(i:Fin 2):Polynomial (OldRing q A):=
  ∑j,Polynomial.C ((rowRead w i j:ℤ):OldRing q A)*Polynomial.X^scaleWeights w j*Polynomial.C (rowSlot q A (w.U j))
theorem freePoly_read (w:WeightedContact V)(A:Rows k n)(i:Fin 2)(t:ℂ)(nt:t≠0)(v:Vec 2)
    (η:OldRing q A→ₐ[ℂ]ℂ)(raw:∀j,η (rowSlot q A (w.U j))=lin (w.U j) (restored w t v)):
    (freePoly w A i).eval₂ η.toRingHom t=lin (rowRead w i) (w.s (t,v)):=by
  have eq:addMap w.U (restored w t v)=(fun j=>w.s (t,v) j/t^scaleWeights w j):=by unfold restored;rw [←add_comp,w.right,add_one]
  let φ:=Polynomial.eval₂RingHom η.toRingHom t
  change φ (freePoly w A i) = _
  unfold freePoly;rw [map_sum φ];unfold lin;apply Finset.sum_congr rfl;intro j _
  simp only [map_mul,map_pow]
  have int(a:OldRing q A):φ (Polynomial.C a)=η a:=Polynomial.eval₂_C ..
  rw [int,int,show φ Polynomial.X=t from Polynomial.eval₂_X ..,map_intCast,raw,show lin (w.U j) _=w.s (t,v) j/t^scaleWeights w j from congrFun eq _]
  field_simp
theorem genuine_speed (w:WeightedContact V)(A:Rows k n)(i:Fin 2)(t:ℂ)(nt:t≠0)
    (p:OldArc (addRead q A) (mulRead q A))(pt:p.clock=t)(h:ℂ→Vec 2)(c:ℂ)
    (act:∀ᶠs in 𝓝 (0:ℂ),(∀j,p.η s (rowSlot q A (w.U j))=lin (w.U j) (restored w t (h s))) ∧
      lin (rowRead w i) (w.s (t,h s))=h s i ∧ h s i=s+c):
    Mero.D (p.readM (freePoly w A i))=1:=by
  let W:Polynomial (OldRing q A):=freePoly w A i
  have eq:p.poly W=ᶠ[𝓝 (0:ℂ)] fun s=>s+c:=by
    filter_upwards [act] with s hs
    change W.eval₂ _ p.clock=_;rw [pt,freePoly_read w A i t nt (h s) (p.η s) hs.1,hs.2.1,hs.2.2]
  apply Subtype.ext
  change Mero.draw ((p.readM W).val)=_
  rw [p.poly_read W]
  apply Mero.eq_germ.mpr
  filter_upwards [eq.deriv.filter_mono nhdsWithin_le_nhds] with s ds
  exact ds.trans ((hasDerivAt_id s).add_const c).deriv
end EAC.ResultI.Weighted15.Leaf16.Spread
end
