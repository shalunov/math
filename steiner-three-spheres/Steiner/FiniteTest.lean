module
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Tactic.Linarith

@[expose] public section

open Polynomial
noncomputable section
namespace Steiner.Arithmetic

/-- No root in any small extension of the prime field excludes all
possible low-degree divisors, hence implies irreducibility. -/
theorem smallFields {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (hd : 0 < f.natDegree)
    (h : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K],
      ∀ (m : ℕ), 0 < m → m ≤ f.natDegree / 2 → Fintype.card K = p^m →
      ∀ x : K, aeval x f ≠ 0) : Irreducible f := by
  apply (hm.irreducible_iff_degree_lt (fun e => hd.ne' (hm.natDegree_eq_zero.mpr e))).mpr
  intro d hdeg hdv
  by_contra hn
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm.ne_zero hdv
  obtain ⟨g,hg,hdiv⟩ := exists_irreducible_of_degree_pos
    (degree_pos_of_ne_zero_of_nonunit hd0 hn)
  let : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let : Field K := AdjoinRoot.instField
  let : Algebra (ZMod p) K := inferInstanceAs (Algebra (ZMod p) (AdjoinRoot g))
  let : Module.Finite (ZMod p) K := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let : Finite K := Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p^g.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,
      (AdjoinRoot.powerBasis hg.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have hpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)
  have hle := (natDegree_le_of_dvd hdiv hd0).trans (natDegree_le_of_degree_le hdeg)
  apply h K g.natDegree hpos hle hcard (AdjoinRoot.root g)
  obtain ⟨u,rfl⟩ := hdiv.trans hdv
  rw [map_mul,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,zero_mul]

theorem liftMonic {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {f : R[X]} (hm : f.Monic) (hi : Irreducible (f.map φ)) :
    Irreducible f := by
  have ho : f ≠ 1 := by
    intro he; rw [he,Polynomial.map_one] at hi
    exact hi.not_isUnit isUnit_one
  refine (irreducible_of_monic hm ho).mpr ?_
  intro a b ma mb hab
  rw [← hab,Polynomial.map_mul] at hi
  rcases hi.isUnit_or_isUnit rfl with h | h
  · left
    exact ma.natDegree_eq_zero.mp ((ma.natDegree_map φ).symm.trans
      ((ma.map φ).natDegree_eq_zero.mpr ((ma.map φ).eq_one_of_isUnit h)))
  right
  exact mb.natDegree_eq_zero.mp ((mb.natDegree_map φ).symm.trans
    ((mb.map φ).natDegree_eq_zero.mpr ((mb.map φ).eq_one_of_isUnit h)))

end Steiner.Arithmetic
