module
public import Steiner.ResidueQuintic

@[expose] public section

namespace Steiner.Arithmetic

def quad {R : Type*} [CommRing R] (x : R) := x^2 + 5*x + 8

section
variable {R : Type*} [Field R] (x : R) (hf : quad x = 0) (hp : (19:R) = 0)

include hf hp

set_option maxHeartbeats 1000000

lemma quad19 : x^(19) = -x - 5 := by
  unfold quad at hf
  linear_combination (x^17 - 5*x^16 - 2*x^15 - 7*x^14 - 6*x^13 - 9*x^12 - 2*x^11 + 6*x^10 + 5*x^9 + 3*x^8 + 2*x^7 + 4*x^6 + 2*x^5 - 4*x^4 + 4*x^3 - 7*x^2 + 3*x + 3) * hf + (x^17 + 3*x^16 + 3*x^15 + 5*x^14 + 5*x^13 + 4*x^12 - x^11 - 4*x^10 - 3*x^9 - 2*x^8 - 2*x^7 - 2*x^6 + x^4 + 2*x^2 - 2*x - 1) * hp

lemma quad_not_fixed : x^(19) ≠ x := by
  intro h
  have he := (quad19 x hf hp).symm.trans h
  unfold quad at hf
  apply one_ne_zero (α:=R)
  linear_combination (3*x - 2) * he + (6) * hf + (-x - 3) * hp



end

open Polynomial Elim IntermediateField
noncomputable section

lemma quad_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (quad X).map φ = quad X := by
  change (mapRingHom φ) (quad X) = quad X
  simp [quad]

theorem quad_irred : Irreducible (quad (X : (ZMod 19)[X])) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hm : Monic (quad (X : (ZMod 19)[X])) := by unfold quad; monicity!
  have hd : natDegree (quad (X : (ZMod 19)[X])) = 2 := by unfold quad; compute_degree!
  apply smallFields hm (by rw [hd]; decide)
  intro K _ _ _ m hpos hle hc x hf
  rw [hd] at hle
  have hp : (19:K) = 0 := char19
  have he : quad x = 0 := by simpa [quad,map_ofNat] using hf
  have h := FiniteField.pow_card x
  rw [hc,show m = 1 by omega,pow_one] at h
  exact quad_not_fixed x he hp h

variable {F E : Type} [Field F] [Field E] [Algebra F E]

lemma powDeg [Fintype F] {p : F[X]} (hi : Irreducible p) (hm : p.Monic)
    {x : E} (hx : x ∈ p.rootSet E) :
    x^(Fintype.card F ^ p.natDegree) = x := by
  have hz := aeval_eq_zero_of_mem_rootSet hx
  have ht : IsIntegral F x := ⟨p,hm,hz⟩
  have he := minpoly.eq_of_irreducible_of_monic hi hz hm
  let L := F⟮x⟯
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional ht
  let : Finite L := Module.finite_of_finite F
  let : Fintype L := Fintype.ofFinite L
  let y : L := ⟨x,mem_adjoin_simple_self F x⟩
  have q := FiniteField.pow_card y
  have d : Module.finrank F L = p.natDegree := by
    rw [show L = F⟮x⟯ from rfl,IntermediateField.adjoin.finrank ht,← he]
  rw [Module.card_eq_pow_finrank (K:=F),d] at q
  exact congrArg (fun t : L => t.val) q

lemma qmove (x : E) (hq : quad x = 0) (hp : (19:E) = 0)
    (h : x^(19^2) = x) : x^(19^5) ≠ x := by
  rw [show (19^5:ℕ) = (19^2)*(19^2)*19 by decide,
    pow_mul,pow_mul,h,h]
  exact quad_not_fixed x hq hp

lemma residuePowers (e : F ≃+* ZMod 19) (hf : (octic (X : E[X])).Splits)
    (hn : (octic (X : E[X])) ≠ 0) :
    ∃ (P Q : Set E), P.ncard = 6 ∧ Q.ncard = 2 ∧ P.Finite ∧ Q.Finite ∧
      (∀ x ∈ P, octic x = 0 ∧ x^(19^5) = x) ∧
      (∀ x ∈ Q, octic x = 0 ∧ x^(19^5) ≠ x) := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fintype F := Fintype.ofEquiv (ZMod 19) e.symm.toEquiv
  have hc : Fintype.card F = 19 := (Fintype.card_congr e.toEquiv).trans (ZMod.card _)
  let w := (algebraMap F E).comp e.symm.toRingHom
  have hp : (19:E) = 0 := by
    simpa [map_ofNat] using congrArg w (show (19:ZMod 19) = 0 by decide)
  have hpc : (19:E[X]) = 0 := by simpa [map_ofNat] using congrArg C hp
  let p : F[X] := f19 X
  let q : F[X] := quad X
  have pm : p.Monic := by unfold p f19; monicity!
  have pd : p.natDegree = 5 := by unfold p f19; compute_degree!
  have qm : q.Monic := by unfold q quad; monicity!
  have qd : q.natDegree = 2 := by unfold q quad; compute_degree!
  have pi : Irreducible p := liftMonic e.toRingHom pm (by
    unfold p; rw [f19_map]; exact quintic_irred)
  have qi : Irreducible q := liftMonic e.toRingHom qm (by
    unfold q; rw [quad_map]; exact quad_irred)
  have ps : (p.map (algebraMap F E)).Splits := by
    apply hf.of_dvd hn
    unfold p; rw [identity19 hpc,f19_map]; exact dvd_mul_left _ _
  have qs : (q.map (algebraMap F E)).Splits := by
    apply hf.of_dvd hn
    unfold q; rw [identity19 hpc,quad_map]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have pz (x : E) (hx : x ∈ p.rootSet E) : f19 x = 0 := by
    simpa [p,f19,map_ofNat] using aeval_eq_zero_of_mem_rootSet hx
  have hz : (0:E) ∉ p.rootSet E := by
    intro h
    apply exclude19_1 0 (pz _ h) hp
    rw [zero_pow (by decide)]
  refine ⟨insert 0 (p.rootSet E),q.rootSet E,?_,?_,(p.rootSet_finite E).insert _,
    q.rootSet_finite E,?_,?_⟩
  · rw [Set.ncard_insert_of_notMem hz (p.rootSet_finite E),← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card,card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible pi) ps,pd]
  · rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible qi) qs,qd]
  · intro x hx
    rw [identity19 hp]
    rcases hx with rfl|hx
    · simp
    rw [pz x hx,mul_zero]
    have hh := powDeg pi pm hx
    rw [hc,pd] at hh
    exact ⟨rfl,hh⟩
  intro x hx
  have hq : quad x = 0 := by
    simpa [q,quad,map_ofNat] using aeval_eq_zero_of_mem_rootSet hx
  have hh := powDeg qi qm hx
  rw [hc,qd] at hh
  refine ⟨?_,qmove x hq hp hh⟩
  rw [identity19 hp]
  unfold quad at hq
  rw [hq,mul_zero,zero_mul]

end
end Steiner.Arithmetic
