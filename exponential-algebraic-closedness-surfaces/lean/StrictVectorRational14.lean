module
public import StrictTupleGeometry14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R J : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsNoetherianRing R]
  [Fintype J]

def singleSlot (i:J) : Polynomial R→ₐ[ℂ]MvPolynomial J R :=
  Polynomial.eval₂AlgHom (coeffInc R J) (X i) (fun _=>Commute.all ..)

theorem poly_place_ext {ϕ ψ : Polynomial R→ₐ[ℂ]ℂ} (base : ϕ.comp Polynomial.CAlgHom=ψ.comp Polynomial.CAlgHom)
    (var : ϕ Polynomial.X=ψ Polynomial.X) : ϕ=ψ := by
  apply AlgHom.toRingHom_injective
  exact Polynomial.ringHom_ext (fun r=>DFunLike.congr_fun base r) var

theorem single_base (i:J) (ρ : MvPolynomial J R→ₐ[ℂ]ℂ) :
    (ρ.comp (singleSlot i)).comp Polynomial.CAlgHom=restrictPlace ρ := by
  ext r
  exact congrArg ρ (Polynomial.eval₂_C ..)

theorem single_x (i:J) (ρ : MvPolynomial J R→ₐ[ℂ]ℂ) :
    (ρ.comp (singleSlot i)) Polynomial.X=slot ρ i :=
  congrArg ρ (Polynomial.eval₂_X ..)

theorem tuple_scalar_projection {P : (R→ₐ[ℂ]ℂ)→(J→ℂ)→Prop} (graph : TupleTest R J P) (i:J) :
    PlaceConstructible (Polynomial R) (fun ω=>∃c,P (ω.comp Polynomial.CAlgHom) c ∧ c i=ω Polynomial.X) := by
  apply (PlaceConstructible.image graph (singleSlot i)).congr
  intro ω
  constructor
  · rintro ⟨ρ,hr,rfl⟩
    exact ⟨slot ρ,single_base i ρ ▸ hr,(single_x i ρ).symm⟩
  · rintro ⟨c,hc,eq⟩
    let ρ:=tuplePlace (ω.comp Polynomial.CAlgHom) c
    exact ⟨ρ,by simpa only [ρ,tuple_restrict,tuple_slot] using hc,poly_place_ext
      ((single_base i ρ).trans (tuple_restrict _ _)) ((single_x i ρ).trans ((congrFun (tuple_slot _ _) i).trans eq))⟩

/-- Rationalize all slots together on ONE nonempty principal open, using actual complex-place
constructibility and single-valuedness, not a separate generic point per coordinate. -/
theorem vector_on_open [Nonempty J] (P : (R→ₐ[ℂ]ℂ)→(J→ℂ)→Prop) (graph : TupleTest R J P)
    (single : ∀τ c d,P τ c → P τ d → c=d) (dense : ∀r:R,r≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ r≠0 ∧ ∃c,P τ c) :
    ∃a b : J→R,∃h:R,h≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ,τ h≠0 →
      (∀i,τ (b i)≠0) ∧ P τ (fun i=>τ (a i)/τ (b i)) := by
  have one (i:J) := rational_function_on_open (fun τ z=>∃c,P τ c ∧ c i=z) (tuple_scalar_projection graph i)
    (fun τ _ _ ⟨c,hc,ec⟩ ⟨d,hd,ed⟩=>ec.symm.trans ((congrFun (single τ c d hc hd) i).trans ed))
    (fun r nr=>by
      obtain ⟨τ,live,c,hc⟩:=dense r nr
      exact ⟨τ,live,c i,c,hc,rfl⟩)
  choose a b h nh good using one
  refine ⟨a,b,∏i,h i,Finset.prod_ne_zero_iff.mpr (fun i _=>nh i),fun τ nz=>?_⟩
  rw [map_prod] at nz
  have live (i:J) := good i τ (Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ i))
  choose v hv ev using fun i=>(live i).2
  let j:J:=Classical.choice (inferInstance : Nonempty J)
  have all : v j=(fun i=>τ (a i)/τ (b i)) :=
    funext fun i=>(congrFun (single τ _ _ (hv j) (hv i)) i).trans (ev i)
  exact ⟨fun i=>(live i).1,all ▸ hv j⟩
end EAC.ResultI.Return14
end
