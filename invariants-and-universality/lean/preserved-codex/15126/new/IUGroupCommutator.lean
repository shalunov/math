import IUGroupSignature

/-!
# Group congruences and the total commutator in §15.12.6

We work with the algebra congruences on the actual three-operation signature.
The Mal'cev term gives permutability, hence an explicit description of joins.
The rectangular term condition detects precisely the commutative groups.
-/

open InvariantsUniversality.ResidualDetector
open IU.Root.Ch17.JointGroups.Boundary

namespace IUGroupPrinted

universe u v

section Permutability

variable {G : Type u} [Group G]

/-- The term (x y⁻¹) z in the signature used for the group equations. -/
def malcev : Term gSig (Fin 3) :=
  tMul (tMul (.var 0) (tInv (.var 1))) (.var 2)

theorem malcev_left (x z : G) : malcev.eval ![x,x,z] = z := by
  change x * x⁻¹ * z = z
  rw [mul_inv_cancel, one_mul]

theorem malcev_right (x y : G) : malcev.eval ![x,y,y] = x := by
  change x * y⁻¹ * y = x
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem preserves_term {V : Type v} (c : Congruence gSig G)
    (t : Term gSig V) (x y : V → G) (h : ∀ i, c.Rel (x i) (y i)) :
    c.Rel (t.eval x) (t.eval y) := by
  induction t with
  | var i => exact h i
  | app o ts ih => exact c.compatible o (fun i => (ts i).eval x) (fun i => (ts i).eval y) ih

/-- One step in each congruence can be taken in either order. -/
theorem commute_congruences (c d : Congruence gSig G) {x y z : G}
    (hxy : c.Rel x y) (hyz : d.Rel y z) :
    ∃ w, d.Rel x w ∧ c.Rel w z := by
  refine ⟨malcev.eval ![x,y,z], ?_, ?_⟩
  · have h := preserves_term d malcev ![x,y,y] ![x,y,z] (by
      intro i
      fin_cases i
      · exact d.refl x
      · exact d.refl y
      · exact hyz)
    rwa [malcev_right] at h
  · have h := preserves_term c malcev ![x,y,z] ![y,y,z] (by
      intro i
      fin_cases i
      · exact hxy
      · exact c.refl y
      · exact c.refl z)
    rwa [malcev_left] at h

private def composite (c d : Congruence gSig G) : Congruence gSig G where
  Rel x z := ∃ y, c.Rel x y ∧ d.Rel y z
  refl x := ⟨x, c.refl x, d.refl x⟩
  symm := by
    rintro x z ⟨y, hxy, hyz⟩
    exact commute_congruences d c (d.symm hyz) (c.symm hxy)
  trans := by
    rintro x y z ⟨a, hxa, hay⟩ ⟨b, hyb, hbz⟩
    obtain ⟨w, haw, hwb⟩ := commute_congruences d c hay hyb
    exact ⟨w, c.trans hxa haw, d.trans hwb hbz⟩
  compatible := by
    intro o x z h
    choose y hc hd using h
    exact ⟨AlgebraOf.eval (σ := gSig) o y, c.compatible o x y hc, d.compatible o y z hd⟩

theorem group_join_rel (c d : Congruence gSig G) (x z : G) :
    (c ⊔ d).Rel x z ↔ ∃ y, c.Rel x y ∧ d.Rel y z := by
  have hc : c ≤ composite c d := fun _ b h => ⟨b, h, d.refl b⟩
  have hd : d ≤ composite c d := fun a _ h => ⟨a, c.refl a, h⟩
  constructor
  · exact fun h => (show c ⊔ d ≤ composite c d from sup_le hc hd) h
  · rintro ⟨y, hxy, hyz⟩
    exact (c ⊔ d).trans ((show c ≤ c ⊔ d from le_sup_left) hxy)
      ((show d ≤ c ⊔ d from le_sup_right) hyz)

theorem group_congruence_modular (G : Type u) [Group G] :
    IsModularLattice (Congruence gSig G) where
  sup_inf_le_assoc_of_le := by
    intro c d e hce x z h
    obtain ⟨hcd, he⟩ := (Congruence.meet_rel _ _ _ _).mp h
    obtain ⟨y, hxy, hyz⟩ := (group_join_rel c d x z).mp hcd
    exact (group_join_rel c (d ⊓ e) x z).mpr
      ⟨y, hxy, hyz, e.trans (e.symm (hce hxy)) he⟩

/-- The hypothesis on the entire equational variety in the ordinary minimum. -/
theorem groupEquations_modular (E : Set (GroupWord × GroupWord)) (U : Type u) :
    EquationsCongruenceModular (groupEquations E) U := by
  intro A inst h
  obtain ⟨g, hg, _⟩ := recognize h
  subst inst
  exact @group_congruence_modular A g

end Permutability

section Commutator

variable {G : Type u} [Group G]

/-- In a commutative group the evaluation splits into the contributions from
the two variable blocks, even when variables repeat or a block is empty. -/
theorem term_separation (hc : ∀ a b : G, a * b = b * a)
    {m n : ℕ} (t : Term gSig (Fin m ⊕ Fin n)) (x : Fin m → G) (y : Fin n → G) :
    t.eval (Sum.elim x y) =
      t.eval (Sum.elim x (fun _ => 1)) * t.eval (Sum.elim (fun _ => 1) y) := by
  induction t with
  | var i =>
    cases i with
    | inl i => exact (mul_one (x i)).symm
    | inr i => exact (one_mul (y i)).symm
  | app o ts ih =>
    cases o with
    | one => exact (mul_one (1 : G)).symm
    | inv =>
      change ((ts 0).eval (Sum.elim x y))⁻¹ =
        ((ts 0).eval (Sum.elim x (fun _ => 1)))⁻¹ * ((ts 0).eval (Sum.elim (fun _ => 1) y))⁻¹
      rw [ih 0, mul_inv_rev, hc]
    | mul =>
      change (ts 0).eval (Sum.elim x y) * (ts 1).eval (Sum.elim x y) =
        ((ts 0).eval (Sum.elim x (fun _ => 1)) * (ts 1).eval (Sum.elim x (fun _ => 1))) *
        ((ts 0).eval (Sum.elim (fun _ => 1) y) * (ts 1).eval (Sum.elim (fun _ => 1) y))
      have swap (a b c d : G) : (a * b) * (c * d) = (a * c) * (b * d) := by
        rw [mul_assoc a b, ← mul_assoc b c d, hc b c, mul_assoc c b d, mul_assoc a c]
      rw [ih 0, ih 1, swap]

private theorem termAbelian_of_commutative (hc : ∀ a b : G, a * b = b * a) :
    TermAbelian gSig G := by
  intro m n t x x' y y' h
  rw [term_separation hc t x y, term_separation hc t x y'] at h
  rw [term_separation hc t x' y, term_separation hc t x' y', mul_left_cancel h]

/-- The conjugation term is constant along the row x = 1. Thus the term
condition forces y x y⁻¹ = x for every x and y. -/
private theorem commutative_of_termAbelian (h : TermAbelian gSig G) (x y : G) :
    x * y = y * x := by
  let t : Term gSig (Fin 1 ⊕ Fin 1) :=
    tMul (tMul (.var (.inr 0)) (.var (.inl 0))) (tInv (.var (.inr 0)))
  have he : t.eval (Sum.elim (fun _ => (1 : G)) (fun _ => 1)) =
      t.eval (Sum.elim (fun _ => (1 : G)) (fun _ => y)) := by
    change (1 : G) * 1 * 1⁻¹ = y * 1 * y⁻¹
    simp
  have hxy := h t (fun _ => 1) (fun _ => x) (fun _ => 1) (fun _ => y) he
  change (1 : G) * x * 1⁻¹ = y * x * y⁻¹ at hxy
  simpa only [one_mul, inv_one, mul_one, inv_mul_cancel_right] using
    congrArg (fun z => z * y) hxy

/-- Equality is the zero congruence in the public representation of δ. -/
theorem totalCommutator_diagonal_iff (G : Type u) [Group G] :
    (∀ a b : G, (Congruence.totalCommutator (σ := gSig) (A := G)).Rel a b → a = b) ↔
      ∀ x y : G, x * y = y * x := by
  constructor
  · intro h
    apply commutative_of_termAbelian
    intro m n t x x' y y' he
    apply h
    apply Congruence.totalCommutator_term_condition t x x' y y'
    rw [he]
    exact Congruence.totalCommutator.refl _
  · intro hc a b hab
    let f : Hom gSig G G := ⟨id, fun _ _ => rfl⟩
    exact Congruence.totalCommutator_le_of_modAbelian f.ker
      (f.ker_termAbelianModulo (termAbelian_of_commutative hc)) hab

end Commutator
end IUGroupPrinted
