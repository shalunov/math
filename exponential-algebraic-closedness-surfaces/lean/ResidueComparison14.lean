module
public import ResidueCoset14
public import RelativeGlobalComparison14
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n k m : ℕ} {L : Type} [Field L] [Algebra ℂ L]

/-- Consume only genuine raw equations on the whole variety and a single open
polynomial at the specialized place. All post-specialization long relations
are absorbed; *no* fiberwise radical-generation assumption is used. -/
theorem split_of_raw_residue {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) (B : Rows n k)
    (C : Rows m n) (D₀ : Rows n m) (ablock : A*B=1) (block : B*A+D₀*C=1)
    {M : ℕ} (hm : 0<m) (hM : 1≤M) (u : Vec k) (z : Fin n → L)
    (az : fieldMap A z = fun i => algebraMap ℂ L (u i)) (surv : ShortNonconstant C z M)
    (curve : Algebra.trdeg ℂ L ≤ 1)
    (P : MvPolynomial (Coord n) ℂ) (F E : LaurentRing L m)
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ, (∀ p∈V,eval (coords p) Q=0) → F ∣ aeval (rawResidue B D₀ u z) Q)
    (e : aeval (rawResidue B D₀ u z) P ∣ E)
    (slab : ∀ r : ℕ, 0<r → ∀ H : RowZ m →+ RowZ r, FullQ (LinearMap.range H.toIntLinearMap) →
      (∀ a : RowZ m, H a = 0 → (∀ i, |a i|≤(M:ℤ)) → a = 0) →
      ∀ c : Multiplicative (RowZ m) →* Lˣ, ∃ G : LaurentRing L r, Irreducible G ∧
      G ∣ coset H c F ∧ ¬G ∣ coset H c E ∧
      (2≤r → ∀ a t, ¬Associated G (single a 1 - single 0 t))) :
    SplitSurvivor V A (fun v => eval v P) u := by
  obtain ⟨r,x,D,S,b,h⟩ := choose_residue_split z
  have pos := residue_positive hm hM C h surv
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨ad,ab⟩ := horizontal_data h A u az
    let H := cosetRows C D
    let c := phase (L := L) C b
    let φ := coset H c
    have matchQ (Q : MvPolynomial (Coord n) ℂ) :
        φ (aeval (rawResidue B D₀ u z) Q) = aeval (restoreModel D b x) Q := coset_raw h A B C D₀ u block ad ab Q
    refine split_of_global_slab hc A u D S b h.id h.offset (residue_dim_le h ⟨B,ablock⟩ ad)
      ad ab P x curve (fun a ha t he => ha (h.free a t he)) (φ F) (φ E)
      (slab _ pos H (cosetRows_full h C D₀ (fast_left A B C D₀ block ad)) (cosetRows_short h C surv) c) ?_ ?_
    · intro Q hQ
      rw [← matchQ]
      exact map_dvd φ (eqs Q hQ)
    · rw [← matchQ]
      exact map_dvd φ e

end EAC.ResultI.Count.HP.Path.Relative
end
