module
public import WeightedContactPlaces15
public import StrictSpecializePoints14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
variable {R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
abbrev Places (R:Type) [CommRing R] [Algebra ℂ R]:=R→ₐ[ℂ]ℂ
def placeVariety (P:Ideal R):Set (Places R):={τ|∀a∈P,τ a=0}
def placeIdeal (S:Set (Places R)):Ideal R where
  carrier:={a|∀τ∈S,τ a=0}
  zero_mem':=by simp
  add_mem':=by intro a b h k τ ht;rw [map_add,h τ ht,k τ ht,zero_add]
  smul_mem':=by intro a b h τ ht;change τ (a*b)=0;rw [map_mul,h τ ht,mul_zero]

theorem placeIdeal_primeVariety (P:Ideal R) [P.IsPrime] : placeIdeal (placeVariety P)=P := by
  apply le_antisymm _ (fun a ha τ ht=>ht a ha)
  intro a h
  by_contra hn
  let π:=Ideal.Quotient.mkₐ ℂ P
  obtain ⟨ω,non⟩:=Return14.affine_nonzero_place (R ⧸ P) (π a) (fun z=>hn (Ideal.Quotient.eq_zero_iff_mem.mp z))
  apply non
  exact h (ω.comp π) (by intro b hb;change ω (π b)=0;rw [show π b=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero])

def placeIrred (S:Set (Places R)):Prop:=S.Nonempty ∧ ∀a b:R,(∀τ∈S,τ a*τ b=0) →
    (∀τ∈S,τ a=0) ∨ (∀τ∈S,τ b=0)

theorem placeIrred_prime_iff (S:Set (Places R)) : placeIrred S ↔ (placeIdeal S).IsPrime := by
  constructor
  · rintro ⟨⟨τ,mem⟩,ip⟩
    refine ⟨?_,fun {a b} hab=>ip a b (fun τ h=>(map_mul τ a b) ▸ hab τ h)⟩
    intro e
    have bad:1∈placeIdeal S:=e ▸ trivial
    exact one_ne_zero ((map_one τ).symm.trans (bad τ mem))
  · intro hp
    constructor
    · by_contra! emp
      exact hp.ne_top (top_unique (fun a _ τ ht=>False.elim (by simpa [emp] using ht)))
    · intro a b h
      exact hp.mem_or_mem (show a*b∈placeIdeal S from fun τ ht=>(map_mul τ a b).trans (h τ ht))

/-- Scheme-theoretic minimality yields maximality for the actual set of
complex points; even a not-necessarily-closed irreducible point family
cannot enlarge the selected component within the special fibre. -/
theorem maximal_special_component (P:Ideal R) (t:R) (min:P∈(Ideal.span {t}).minimalPrimes) :
    placeIrred (placeVariety P) ∧ (∀τ∈placeVariety P,τ t=0) ∧
    ∀S:Set (Places R),placeVariety P⊆S → (∀τ∈S,τ t=0) → placeIrred S → S=placeVariety P := by
  letI : P.IsPrime:=min.1.1
  have idP:=placeIdeal_primeVariety P
  refine ⟨(placeIrred_prime_iff _).mpr (by rw [idP];infer_instance),fun τ ht=>ht t (min.1.2 (Ideal.mem_span_singleton_self t)),?_⟩
  intro S le vanish prime
  have sub:placeIdeal S≤P:=by rw [←idP];exact fun a ha τ ht=>ha τ (le ht)
  have other:=min.2 ⟨(placeIrred_prime_iff _).mp prime,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr vanish)⟩ sub
  exact le_antisymm (fun τ h a ha=>(other ha : a∈placeIdeal S) τ h) le

/-- The independent branch residues are dominant at actual ordinary
complex points of the selected component, not just independent formal
symbols on an auxiliary field. -/
theorem component_projection {d:ℕ} {L:Type} [Field L] [Algebra ℂ L]
    (θ:R→ₐ[ℂ]L) (z:Fin d→R) (ind:AlgebraicIndependent ℂ (θ∘z)) :
    Dominant (placeVariety (RingHom.ker θ.toRingHom)) (fun τ i=>τ (z i)) := by
  let P:=RingHom.ker θ.toRingHom
  haveI : P.IsPrime:=RingHom.ker_isPrime _
  intro f hf hv y
  obtain ⟨p,he⟩:=as_polynomial hf
  have v:MvPolynomial.aeval (R:=ℂ) z p∈placeIdeal (placeVariety P) := by
    intro τ ht
    rw [MvPolynomial.comp_aeval_apply z τ p]
    exact (he _).symm.trans (hv τ ht)
  rw [placeIdeal_primeVariety] at v
  have eq : MvPolynomial.aeval (R:=ℂ) (θ∘z) p=0 :=
    (MvPolynomial.comp_aeval_apply z θ p).symm.trans v
  rw [he,(algebraicIndependent_iff.mp ind) p eq,map_zero]

end EAC.ResultI.Weighted15
end
