module
public import WeightedLiteralBlocks16
public import WeightedComponentImage16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {E:Type} [Field E] [Algebra ℂ E]
/-- Literal source contact and base condition from the true normalized scaled
component, actual retained equations, and one dominating pair of Newton edges.
No principal avoidance certificate, analytic sheet, good contact or limiting
wall current is an input. -/
theorem physical_contact_on_base {V:Set (Point n)}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    (q:Ideal A)[q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime q)](t:A)(c:Fin n→A)
    (ord:Irreducible (algebraMap A (Localization.AtPrime q) t))(mn:q∈(Ideal.span {t}).minimalPrimes)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3)
    (pr:ClosedPrime (componentImage q c))
    (act:∀x∈componentImage q c,∀s:ℂ,s≠0→weightScale (fun k=>if k∈slow then a else b) s x∈componentImage q c)
    (i j:Fin P.m)(l h:Fin B.m)
    (first:NewtonWall (supportRows (supportEmb slow) P.row) i j)
    (second:NewtonWall (supportRows (supportEmb slowᶜ) B.row) l h)
    (dom:Dominant (componentImage q c) (truePair (rowFormC∘P.row) (rowFormC∘B.row) ((i,j),(l,h))))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f)
    (α:ScaledChart ℂ (f∘physicalCoordinates (addClosure V) U (fun k=>if k∈slow then a else b))→ₐ[ℂ]A)
    (gen:∀j,α (chartGen _ j)=j.elim t c):
    ∃h:WeightedContact V,h.onBase:=by
  let S:=componentImage q c
  let w:=fun k=>if k∈slow then a else b
  let e:=supportEmb slow
  let g:=supportEmb slowᶜ
  let p:=supportRows e P.row
  let v:=supportRows g B.row
  letI:Nonempty (Fin P.m):=⟨i⟩
  letI:Nonempty (Fin B.m):=⟨l⟩
  have eqp:blockRow e p=rowFormC∘P.row:=blockRow_eq_rows e (supportEmb_range slow) P.row P.supp
  have eqv:blockRow g v=rowFormC∘B.row:=blockRow_eq_rows g (supportEmb_range slowᶜ) B.row B.supp
  have up:=normalized_dimension q t (fun z=>ord.ne_zero (by rw [z,map_zero])) (mn.1.2 (Ideal.mem_span_singleton_self _)) c upper
  have wa (j):w (e j)=a:=by
    have hit:e j∈slow:=((Fintype.equivFin slow).symm j).property
    exact if_pos hit
  have wb (j):w (g j)=b:=by
    have er:range g=slowᶜ:=supportEmb_range (slowᶜ : Set (Fin n))
    have s:g j∈slowᶜ:=er.subset ⟨j,rfl⟩
    exact if_neg s
  have bp:=lt_trans ap gap
  have wp (j):0<w j:=by dsimp [w];split <;>assumption
  have ind:Dominant S (fun x=>![(blockRow e p i-blockRow e p j) x,(blockRow g v l-blockRow g v h) x]):=by rw [eqp,eqv];exact dom
  have dense:=geometric_two_fan_contact pr up w wp act e p g v i j l h first second ap bp wa wb ind
  rw [eqp,eqv] at dense
  obtain ⟨s,good,u,k,an,frame,face⟩:=normalized_persistent_sheet q c t ord mn upper pr up _ _ dense
  have ds:=distinct_pairs _ _ s good
  apply contact_of_parameter_sheet U H right left slow proper inh a b ap gap P B s ds.1 ds.2 u k an _ face
  filter_upwards [frame] with z hz
  obtain ⟨ω,time,co⟩:=hz.2
  refine ⟨hz.1,(physical_locus_places V U w f fi _ _).mpr ⟨ω.comp α,?_⟩⟩
  intro r
  change ω (α (chartGen _ r))=deform z.1 (k z) r
  rw [gen];cases r with
  | none=>exact time
  | some j=>exact congrFun co j
end EAC.ResultI.Weighted15.Fan
end
