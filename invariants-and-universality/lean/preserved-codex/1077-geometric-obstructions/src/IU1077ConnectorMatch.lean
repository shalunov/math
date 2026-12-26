import IU1077PowerContact
set_option autoImplicit false
namespace IU1077.Graded
open Presentation Function Subgroup
variable {Q : Type} [Group Q]

/-- Transporting the two ends across powers gives a double-coset
comparison of the connectors. -/
theorem bridge_dc {a u v g h : Q} {i j k l : ℤ}
    (hx : u*a^i = v*a^j) (hy : u*g*a^k = v*h*a^l) : DC a g h := by
  have e : v = u * a^(i-j) := by rw [zpow_sub,← mul_assoc,hx,mul_inv_cancel_right]
  rw [e,mul_assoc u,mul_assoc u,mul_assoc u] at hy
  have e' := mul_left_cancel hy
  refine ⟨-(i-j),k-l,?_⟩
  rw [zpow_neg,zpow_sub a k l,← mul_assoc, mul_assoc _ g, e',← mul_assoc,inv_mul_cancel_left,
    mul_inv_cancel_right]

theorem shifted {a u v : Q} {i j : ℤ} (h : u*a^i = v*a^j) : u⁻¹*v ∈ zpowers a := by
  refine mem_zpowers_iff.mpr ⟨i-j,?_⟩
  apply mul_left_cancel (a := u)
  rw [zpow_sub,← mul_assoc,h,mul_inv_cancel_right,mul_inv_cancel_left]

namespace Parameters
variable (P : Parameters)
abbrev Position := Fin (P.gaps+1)

def connector (f : F₂ →* Q) (i : Fin 2) (T : Word) (r : P.Position) : Q :=
  if r = 0 then f (FreeGroup.of i) else value f T

def prefixAt (A : Word) (i : Fin 2) (T : Word) (r : P.Position) : F₂ :=
  if r = 0 then 1 else
    FreeGroup.of i * spell (blocks A T (P.n+i.val) (r.val-1))

theorem two_nonzero (h : 2 ≤ P.gaps) (σ : P.Position ≃ P.Position) :
    ∃ r : P.Position, r ≠ 0 ∧ σ r ≠ 0 := by
  let i : P.Position := ⟨1,by omega⟩
  let j : P.Position := ⟨2,by omega⟩
  by_cases hi : σ i = 0
  · exact ⟨j,fun e => (by decide : 2 ≠ (0:ℕ)) (congrArg Fin.val e),
      fun e => (by decide : 2 ≠ (1:ℕ)) (congrArg Fin.val (σ.injective (e.trans hi.symm)))⟩
  exact ⟨i,fun e => (by decide : 1 ≠ (0:ℕ)) (congrArg Fin.val e),hi⟩

theorem leading_unique {k : ℕ} {A T U : Word} {i j : Fin 2}
    (hi : P.allowed (P.catalog k) A i T) (hj : P.allowed (P.catalog k) A j U)
    (h : DC (value (P.q k) A) (P.q k (FreeGroup.of i)) (P.q k (FreeGroup.of j))) :
    i = j := by
  by_cases he : i = j
  · exact he
  rcases hi.2.2.1 with ha|ha <;> rcases hj.2.2.1 with hb|hb
  · exact ha.trans hb.symm
  · subst i
    exact (hb h).elim
  · subst j
    exact (ha ((dc_equiv _).symm h)).elim
  by_cases e : i = 0
  · subst i
    exact (hb h).elim
  have ej : j = 0 := by omega
  subst j
  exact (ha ((dc_equiv _).symm h)).elim

/-- An arbitrary permutation is allowed in this comparison. The
exceptional leading slot must match the exceptional leading slot,
because all remaining slots carry one and the same double coset. -/
theorem connector_match {k : ℕ} {A T U : Word} {i j : Fin 2}
    (hg : 2 ≤ P.gaps)
    (hi : P.allowed (P.catalog k) A i T) (hj : P.allowed (P.catalog k) A j U)
    {σ : P.Position ≃ P.Position}
    (h : ∀ r, DC (value (P.q k) A) (P.connector (P.q k) i T r)
      (P.connector (P.q k) j U (σ r))) :
    σ 0 = 0 ∧ i = j ∧ T = U := by
  obtain ⟨r,hr,hs⟩ := P.two_nonzero hg σ
  have htu := h r
  rw [connector,connector,ite_eq_right hr,ite_eq_right hs] at htu
  have ht := transversal_unique (P.q k) hi.1 hj.1 htu
  have h₀ := h 0
  rw [connector,connector,ite_eq_left rfl] at h₀
  have he : σ 0 = 0 := by
    by_contra hn
    rw [ite_eq_right hn,← ht] at h₀
    exact hi.2.2.2 h₀
  rw [ite_eq_left he] at h₀
  exact ⟨he,P.leading_unique hi hj h₀,ht⟩

end Parameters
end IU1077.Graded
