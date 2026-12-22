module
public import ECCountNestedCertificate16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem guard_poly {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{C:Rows m n}{F:LaurentRing (slowField q A) m}
    (D:PhysicalGenerator hq hc A C F):∃g:(Coord n→ℂ)→ℂ,Poly g ∧ (∃p∈V,g (coords p)≠0) ∧
      ∀p:Point n,Torus p.2→(g (coords p)≠0↔D.live p):=by
  have reg(i:Fin n⊕Fin k):RegularFn (fun p=>EAC.joint A p i):=by
    rcases i with i|i;exact signal_regular (raw (.inl i));exact signal_regular (character (A i))
  obtain ⟨g,h,pg,ph,evals⟩:=regular_poly reg (poly_eval (slotPoly A D.guard))
  have eq (p:Point n)(hp:Torus p.2):g (coords p)≠0 ↔ D.live p:=by
    rw [←(evals p hp).2,mul_ne_zero_iff]
    exact and_iff_left (evals p hp).1
  obtain ⟨p,hp,live⟩:=D.regular_guard
  exact ⟨g,pg,⟨p,hp,(eq p (hc.1 _ hp)).mpr live⟩,eq⟩

theorem product_proper (ir:Irred V){f g:(Coord n→ℂ)→ℂ}(pf:Poly f)(pg:Poly g)
    (a:∃p∈V,f (coords p)≠0)(b:∃p∈V,g (coords p)≠0):∃p∈V,f (coords p)*g (coords p)≠0:=by
  by_contra! zero
  obtain ⟨p,hp,ne⟩:=a;obtain ⟨z,hz,nz⟩:=b
  exact (ir.2 _ _ pf pg zero).elim (fun h=>ne (h p hp)) (fun h=>nz (h z hz))

/-- A single genuine principal test, chosen before analytic slices, covers
both flat-specialization denominators and the original requested exclusion.
Only the positive-mass argument must keep this one test nonzero. -/
theorem nested_guard (hq:Generic V q)(hc:ClosedG V)(ir:Irred V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1){F:LaurentRing (slowField q (noneRows n)) k}{G:LaurentRing (slowField q A) m}
    (P:PhysicalGenerator hq hc (noneRows n) A F)(Q:PhysicalGenerator hq hc A C G)
    {R:Point n→Prop}{f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    ∃h:(Coord n→ℂ)→ℂ,Poly h ∧(∃p∈V,h (coords p)≠0) ∧
    (∀p:Point n,Torus p.2→(h (coords p)≠0↔P.live p ∧Q.live p ∧f (coords p)≠0)) ∧
    ∀x:Vec n,x∈addClosure V→P.vanishes (graph x)→Q.vanishes (graph x)→
      h (coords (graph x))≠0→graph x∈V ∧R (graph x):=by
  obtain ⟨c,pc,nc,cc⟩:=guard_poly P
  obtain ⟨d,pd,nd,dd⟩:=guard_poly Q
  let h:=fun z=>c z*(d z*f z)
  have ph:Poly h:=pc.mul (pd.mul hp.1)
  have nz:=product_proper ir pc (pd.mul hp.1) nc (product_proper ir pd hp.1 nd hp.2.1)
  have eq (p:Point n)(tor:Torus p.2):h (coords p)≠0↔P.live p ∧Q.live p ∧f (coords p)≠0:=by
    simp only [h,mul_ne_zero_iff,cc p tor,dd p tor]
  refine ⟨h,ph,nz,eq,?_⟩
  intro x xh pv qv e
  obtain ⟨pl,ql,nf⟩:=(eq (graph x) (expo_torus x)).mp e
  have v:=nested_member hq hc A B C D split P Q (graph x) xh (expo_torus x) pl pv ql qv
  exact ⟨v,hp.2.2 _ v nf⟩
end EAC.ResultI.Weighted15.Block16
end
