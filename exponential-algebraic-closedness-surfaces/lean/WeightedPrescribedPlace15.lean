module
public import WeightedJointLimit15
public import StrictFractionPlace16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Toric16
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] {d:ℕ}
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S]

/-- A place of the finite integral numerator model extends back to the actual
coordinate ring at every nonzero denominator; restriction and all original
coordinate values are preserved. -/
theorem denominator_place {ι:Type} (s:ι→S) (gen:Algebra.adjoin ℂ (range s)=⊤) (c:ι→BP d)
    (T:Subalgebra (BP d) S) (z:ι→T) (eq:∀i,(z i:S)=c i • s i)
    (σ:T→ₐ[ℂ]ℂ) (v:Vec d) (o:overPlace (aeval v) σ) (nz:∀i,eval v (c i)≠0):
    ∃τ:S→ₐ[ℂ]ℂ,overPlace (aeval v) τ ∧ (∀t:T,τ t=σ t) ∧ ∀i,τ (s i)=σ (z i)/eval v (c i):=by
  let K:=FractionRing S
  let j:=IsScalarTower.toAlgHom ℂ S K
  let φ:=j.comp (T.val.restrictScalars ℂ)
  have inj:Function.Injective φ:=(IsFractionRing.injective S K).comp Subtype.val_injective
  let R:=Place.domain φ σ
  let ω:=Place.lift φ σ inj
  have coord (i):Place.Rel φ σ (j (s i)) (σ (z i)/eval v (c i)):=by
    have e:σ (algebraMap (BP d) T (c i))=eval v (c i):=o (c i)
    refine ⟨z i,algebraMap (BP d) T (c i),e ▸ nz i,?_,by rw [e,div_mul_cancel₀ _ (nz i)]⟩
    change j (s i)*j (algebraMap (BP d) S (c i))=j ((z i:S))
    rw [eq,Algebra.smul_def,map_mul,mul_comm]
  have all (x:S):j x∈R:=by
    have inc:Algebra.adjoin ℂ (range s)≤R.comap j:=Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact ⟨_,coord i⟩)
    exact inc (gen ▸ Algebra.mem_top)
  let τ:=ω.comp (j.codRestrict R all)
  have rt (a:T):τ a=σ a:=Place.rel_unique φ σ inj (Place.value_rel φ σ ⟨j (a:S),all _⟩) (Place.rel_orig φ σ a)
  refine ⟨τ,fun b=>(rt (algebraMap (BP d) T b)).trans (o b),rt,fun i=>?_⟩
  exact Place.rel_unique φ σ inj (Place.value_rel φ σ ⟨j (s i),all _⟩) (coord i)
end EAC.ResultI.Weighted15
end
