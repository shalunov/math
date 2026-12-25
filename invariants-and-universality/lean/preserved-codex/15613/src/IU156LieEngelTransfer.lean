module
public import IU156LieEngelExpansion

/-! Theorem 15.6.1, printed p. 302. Extract the coefficients by retaining
one, two and three variables in turn, then transfer every identity to
the alternating example. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.LieEngel
noncomputable section
open AdditiveWord

variable {K A B : Type u} [Field K] [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]

def CoefficientsZero (p : AdditiveWord K) : Prop :=
  (∀ i, p.linear i = 0) ∧
  (∀ i j, i ≠ j → pairCoeff p i j = 0) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → tripleCoeff p i j k = 0)

/-- A surviving triple supplies the nonzero evaluations in each degree. -/
theorem coefficients (hA : Engel A) (a b c : A) (hne : ⁅⁅a, b⁆, c⁆ ≠ 0)
    (p : AdditiveWord K) (hp : ∀ v : ℕ → A,
      p.eval (fun x y => ⁅x, y⁆) (fun k x => k • x) v = 0) : CoefficientsZero p := by
  have hab : ⁅a, b⁆ ≠ 0 := fun h => hne (by rw [h, zero_lie])
  have ha : a ≠ 0 := fun h => hab (by rw [h, zero_lie])
  have hz (v : ℕ → A) (s : Finset ℕ) : expand3 p s v = 0 :=
    (eval_cut3 hA p s v).symm.trans (hp _)
  have hd (v : ℕ → A) (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) : delta p v i s = 0 := by
    have h := hz v (insert i s)
    rw [expand3_insert hA p v hi, hz, zero_add] at h
    exact h
  have h₁ (v : ℕ → A) (i : ℕ) : p.linear i • v i = 0 := by
    simpa [delta, one] using hd v i ∅ (by simp)
  have h₂ (v : ℕ → A) (i j : ℕ) (hij : i ≠ j) : pair p v i j = 0 := by
    have h := hd v i (insert j ∅) (by simp [hij])
    rw [delta_insert hA p v i (by simp : j ∉ (∅ : Finset ℕ)), hd v i ∅ (by simp),
      zero_add, Finset.sum_empty, add_zero] at h
    exact h
  have h₃ (v : ℕ → A) (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      triple p v i j k = 0 := by
    have h := hd v i (insert j {k}) (by simp [hij, hik])
    rw [delta_insert hA p v i (by simpa using hjk : j ∉ ({k} : Finset ℕ)),
      hd v i {k} (by simpa using hik), h₂ v i j hij, zero_add, zero_add,
      Finset.sum_singleton] at h
    exact h
  refine ⟨fun i => coeff_zero ha (h₁ (fun _ => a) i), ?_, ?_⟩
  · intro i j hij
    apply coeff_zero hab
    have h := h₂ (fun l => if l = i then a else b) i j hij
    rw [pair_eq] at h
    simpa [hij.symm] using h
  · intro i j k hij hik hjk
    apply coeff_zero hne
    have h := h₃ (fun l => if l = i then a else if l = j then b else c) i j k hij hik hjk
    rw [triple_eq hA] at h
    simpa [hij.symm, hik.symm, hjk.symm] using h

/-- Reassemble the word one variable at a time, adding every unordered
pair and triple precisely once. -/
theorem eval_zero (hB : Engel B) (p : AdditiveWord K) (h : CoefficientsZero p) (v : ℕ → B) :
    p.eval (fun x y => ⁅x, y⁆) (fun k x => k • x) v = 0 := by
  have hd (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) : delta p v i s = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [delta, one, h.1 i]
    | @insert j s hj ih =>
      have hij : i ≠ j := fun e => hi (e.symm ▸ Finset.mem_insert_self j s)
      have hsi : i ∉ s := fun hh => hi (Finset.mem_insert_of_mem hh)
      rw [delta_insert hB p v i hj, ih hsi, pair_eq, h.2.1 i j hij,
        zero_smul, zero_add, zero_add]
      apply Finset.sum_eq_zero
      intro k hk
      have hik : i ≠ k := fun e => hsi (e.symm ▸ hk)
      have hjk : j ≠ k := fun e => hj (e.symm ▸ hk)
      rw [triple_eq hB, h.2.2 i j k hij hik hjk, zero_smul]
  have hz (s : Finset ℕ) : expand3 p s v = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [expand3]
    | @insert i s hi ih => rw [expand3_insert hB p v hi, ih, hd i s hi, zero_add]
  let F : B →ₗ[K] B →ₗ[K] B :=
    LinearMap.mk₂ K (fun x y : B => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  exact (eval_on_vars F p p.vars (Finset.Subset.refl _) v).symm.trans
    ((eval_cut3 hB p p.vars v).trans (hz _))

/-- Every Lie algebra with alternating triples, including the construction
on p. 301, belongs to the original variety. -/
theorem transfer {E : Set (AdditiveWord K × AdditiveWord K)}
    (hA : Engel A) (a b c : A) (hne : ⁅⁅a, b⁆, c⁆ ≠ 0)
    (ha : LieModels E A) (hB : Engel B) : LieModels E B := by
  intro e he v
  have hz (x : ℕ → A) :
      (difference e).eval (fun y z => ⁅y, z⁆) (fun k y => k • y) x = 0 := by
    rw [difference, eval, eval, ← sub_eq_add_neg, sub_eq_zero]
    exact ha e he x
  have h := eval_zero hB (difference e) (coefficients hA a b c hne _ hz) v
  rw [difference, eval, eval, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

#print axioms coefficients
#print axioms eval_zero
#print axioms transfer

end
end IU.Root.Ch17.JointGroups.Boundary.LieEngel
