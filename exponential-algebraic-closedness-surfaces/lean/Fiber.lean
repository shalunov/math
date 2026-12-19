module
public import FiberRank
@[expose] public section
noncomputable section
open Set Cardinal Algebra MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] {n d k : ℕ} {V : Set (Point n)}
  {e : ℂ →+* K} {z : Signals n → K}

/-- Specialization retaining the complete ideal of the character coordinates. -/
def specialized (V : Set (Point n)) (e : ℂ →+* K) (z : Signals n → K) :=
  {p ∈ V | ∀ P : MvPolynomial (Signals n) ℂ,
    eval₂Hom e z P = 0 → eval (signals p) P = 0}

theorem signal_regular (j : Signals n) : RegularFn (fun p => signals p j) := by
  rcases j with i|(i|(a|a))
  · exact ⟨_,_,Poly.x i,Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩
  · refine ⟨_,_,Poly.c 1,Poly.x (Sum.inr i : Coord n),?_⟩
    exact fun p hp => ⟨hp i,inv_mul_cancel₀ (hp i)⟩
  · exact clear_pair (k := 1) (fun _ => a) (Poly.x (.inl 0))
  · exact clear_pair (k := 1) (fun _ => a) (Poly.x (.inr 0))

theorem specialized_closed (hc : ClosedG V) (e : ℂ →+* K) (z : Signals n → K) :
    ClosedG (specialized V e z) := by
  refine ⟨fun p hp => hc.1 p hp.1,fun p hp h => ?_⟩
  refine ⟨hc.2 p hp (fun f hf hz => h f hf (fun r hr => hz r hr.1)),?_⟩
  intro P he
  obtain ⟨g,b,hg,_,hr⟩ := regular_poly signal_regular (poly_eval P)
  have hz : g (coords p) = 0 := h _ hg (fun r hr' => by
    rw [← (hr r (hc.1 r hr'.1)).2]
    exact mul_eq_zero_of_left (hr'.2 P he) _)
  exact (mul_eq_zero.mp ((hr p hp).2.trans hz)).resolve_right (hr p hp).1

theorem specialize_zero (hc : ClosedG V) (ha : Agree signals V z e)
    {ι : Type} (u : ι → Signals n) (P : MvPolynomial ι ℂ) :
    eval₂Hom e (z ∘ u) P = 0 ↔ ∀ p ∈ specialized V e z, eval (signals p ∘ u) P = 0 := by
  rw [← reindex_eval]
  constructor
  · intro h p hp
    rw [← reindex_C]
    exact hp.2 _ h
  · intro h
    by_contra hn
    obtain ⟨t,ht,he⟩ := realize_e e z _ hn
    obtain ⟨p,hp,rfl⟩ := signals_closed hc t (ha t he)
    rw [reindex_C] at ht
    exact ht (h p ⟨hp,he⟩)

theorem specialized_irred (hc : ClosedG V) (ha : Agree signals V z e) :
    Irred (specialized V e z) := by
  constructor
  · by_contra he
    have hl := (specialize_zero hc ha raw 1).mpr (fun p hp => (he ⟨p,hp⟩).elim)
    exact one_ne_zero ((map_one _).symm.trans hl)
  · intro f g hf hg h
    obtain ⟨P,hP⟩ := as_polynomial hf
    obtain ⟨Q,hQ⟩ := as_polynomial hg
    simp_rw [hP,hQ] at h ⊢
    have hh := (specialize_zero hc ha raw (P*Q)).mpr (fun p hp => by rw [map_mul]; exact h p hp)
    rw [map_mul,mul_eq_zero] at hh
    exact hh.imp (specialize_zero hc ha raw P).mp (specialize_zero hc ha raw Q).mp

theorem specialize_independent (hc : ClosedG V) (ha : Agree signals V z e) (u : Fin d → Signals n) :
    Dominant (specialized V e z) (fun p => signals p ∘ u) ↔
      Function.Injective (eval₂Hom e (z ∘ u)) := by
  constructor
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro P hp
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    exact h _ (poly_eval P) ((specialize_zero hc ha u P).mp hp) y
  · intro h f hf hh y
    obtain ⟨P,hP⟩ := as_polynomial hf
    simp_rw [hP] at hh ⊢
    have hz := h (((specialize_zero hc ha u P).mpr hh).trans (map_zero _).symm)
    rw [hz,map_zero]

variable [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem specialized_dimension (hc : ClosedG V) (hq : Generic V q)
    (ha : Agree signals V (values q) e)
    {a : Fin 2 → K} (hi : AlgebraicIndependent ℂ a)
    (hs : range a ⊆ ran q Prod.fst) (ht : ran q Prod.fst ⊆ (geom K).closure (range a))
    (he : ∀ x, x ∈ e.range ↔ x ∈ (geom K).closure (range a)) (A : Rows k n) (d : ℕ) :
    AtLeast (specialized V e (values q)) (fun p => monMap A p.2) d ↔
      AtLeast V (joint A) (d+2) := by
  have hr : AtLeast V (joint A) (d+2) ↔
      (↑(d+2) : Cardinal) ≤ (geom K).cRk (ran q Prod.fst ∪ mySet q A) :=
    ⟨joint_low hc hq,fun h => rank_high hq (by rwa [ran_joint])⟩
  rw [hr]
  let y := fun j => q (fun p => monMap A p.2 j)
  rw [show mySet q A = range y from rfl,relative_rank hi hs ht]
  refine exists_congr fun u => ?_
  exact (specialize_independent hc ha (fun i => character (A (u i)))).trans
    (independent_over_moved he (y ∘ u))
end EAC.ResultI
end
