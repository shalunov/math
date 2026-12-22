module
public import StrictFibreComponentDegree15
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d:ℕ} {T:Type} [CommRing T] [IsDomain T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
def placeImage (z:Fin n→T) : Set (Vec n) := {v | ∃τ:T→ₐ[ℂ]ℂ, (fun i=>τ (z i))=v}
theorem all_places_separate {v:T} (h:∀τ:T→ₐ[ℂ]ℂ,τ v=0) : v=0 := by
  by_contra nz
  obtain ⟨τ⟩:=affine_place_exists T
  obtain ⟨ω,live,_⟩:=Normal14.affine_dense τ v nz
  exact live 0 (h (ω 0))
theorem place_eval {J:Type} (z:J→T) (τ:T→ₐ[ℂ]ℂ) (P:MvPolynomial J ℂ) :
    τ (aeval z P)=eval (fun i=>τ (z i)) P := by
  rw [MvPolynomial.comp_aeval_apply]; rfl
theorem place_prime (z:Fin n→T) (sur:Function.Surjective (aeval (R:=ℂ) z)) : ClosedPrime (placeImage z) := by
  obtain ⟨τ⟩:=affine_place_exists T
  refine ⟨⟨_,τ,rfl⟩,fun b van=>?_,fun f g hf hg van=>?_⟩
  · let t:=aeval (R:=ℂ) z
    let u:=aeval (R:=ℂ) b
    have ker:RingHom.ker t.toRingHom≤RingHom.ker u.toRingHom := by
      intro P hp
      change eval b P=0
      apply van _ (poly_eval P)
      rintro _ ⟨ω,rfl⟩
      rw [←place_eval,show aeval z P=0 from hp,map_zero]
    let η:=AlgHom.liftOfSurjective t sur u ker
    refine ⟨η,funext (fun i=>?_)⟩
    exact (congrArg η (aeval_X z i).symm).trans ((AlgHom.liftOfSurjective_apply t sur u ker (X i)).trans (aeval_X b i))
  · obtain ⟨F,ef⟩:=as_polynomial hf
    obtain ⟨G,eg⟩:=as_polynomial hg
    have eq : (aeval z F)*(aeval z G)=0 := by
      apply all_places_separate
      intro ω
      rw [map_mul,place_eval,place_eval,←ef,←eg]
      exact van _ ⟨ω,rfl⟩
    rcases mul_eq_zero.mp eq with nf|ng
    · exact Or.inl (fun _ ⟨ω,e⟩=>e ▸ ((ef _).trans ((place_eval z ω F).symm.trans (nf ▸ map_zero ω))))
    · exact Or.inr (fun _ ⟨ω,e⟩=>e ▸ ((eg _).trans ((place_eval z ω G).symm.trans (ng ▸ map_zero ω))))

theorem place_indep (z:Fin n→T) (s:Fin d ↪ Fin n) :
    Dominant (placeImage z) (fun p i=>p (s i)) ↔ AlgebraicIndependent ℂ (fun i=>z (s i)) := by
  constructor
  · intro dom
    apply algebraicIndependent_iff.mpr
    intro P h
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    apply dom _ (poly_eval P)
    rintro _ ⟨τ,rfl⟩
    exact (place_eval (fun i=>z (s i)) τ P).symm.trans (h ▸ map_zero τ)
  · intro ind f hf vanish v
    obtain ⟨P,e⟩:=as_polynomial hf
    have zero : (aeval (R:=ℂ) (fun i=>z (s i))) P=0 := by
      apply all_places_separate
      intro τ
      rw [place_eval,←e]
      exact vanish _ ⟨τ,rfl⟩
    rw [e,(algebraicIndependent_iff.mp ind) P zero,map_zero]

theorem place_exact_degree (z:Fin n→T) (sur:Function.Surjective (aeval (R:=ℂ) z)) (deg:trdeg ℂ T=d) :
    AtLeast (placeImage z) id d ∧ ¬AtLeast (placeImage z) id (d+1) := by
  have span:adjoin ℂ (range z)=⊤ := by rw [adjoin_range_eq_range_aeval,AlgHom.range_eq_top]; exact sur
  let U:=adjoin ℂ (range z)
  have onto : Function.Surjective (algebraMap U T) := fun x=>⟨⟨x,show x∈adjoin ℂ (range z) from span ▸ trivial⟩,rfl⟩
  letI : Algebra.IsAlgebraic U T:=⟨fun x=>by obtain ⟨j,rfl⟩:=onto x; exact isAlgebraic_algebraMap j⟩
  obtain ⟨Z,sub,bas⟩:=exists_isTranscendenceBasis_subset (R:=ℂ) (range z)
  have count: #(Fin d)≤#Z := by rw [mk_fin,bas.cardinalMk_eq_trdeg,deg]
  obtain ⟨u⟩:=(Cardinal.le_def _ _).mp count
  choose pick is using fun i : Fin d=>sub (u i).property
  let s : Fin d↪Fin n := ⟨pick,fun i j e=>u.injective (Subtype.ext ((is i).symm.trans (e ▸ is j)))⟩
  refine ⟨⟨s,(place_indep z s).mpr ?_⟩,?_⟩
  · change AlgebraicIndependent ℂ (fun i=>z (pick i))
    simp_rw [is]; exact bas.1.comp u u.injective
  · rintro ⟨v,dom⟩
    have h:=((place_indep z v).mp dom).cardinalMk_le_trdeg
    rw [mk_fin,deg] at h
    exact (Nat.not_succ_le_self d) (by exact_mod_cast h)
end EAC.ResultI.Return14
end
