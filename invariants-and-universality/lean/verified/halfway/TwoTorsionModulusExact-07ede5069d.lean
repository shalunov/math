module
public import MixedStratumDescentExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators
open Function MeasureTheory
noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A B : I → Type*} {D : Type*}
variable [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [AddCommGroup D]

/-- Two distinct annihilating coordinates make simultaneous modular
replacement valid, including replacement of one annihilating coordinate. -/
theorem two_anchors_modular_replacement (f : MultilinearMap ℤ A D)
    (m : ℕ) {s t : I} (hst : s ≠ t) {a b : ∀ i, A i}
    (ha : m • a s = 0 ∧ m • a t = 0) (hb : m • b s = 0 ∧ m • b t = 0)
    (h : ∀ i, ∃ d : A i, a i-b i = m • d) : f a = f b := by
  apply sub_eq_zero.mp
  have e := f.map_sub_map_piecewise a b Finset.univ
  have p : (Finset.univ : Finset I).piecewise b a = b := by simp
  rw [p] at e
  rw [e]
  apply Finset.sum_eq_zero
  intro i _
  let u (j : I) := if j ∈ (Finset.univ : Finset I) → j < i then a j
    else if i = j then a j - b j else b j
  change f u = 0
  have hu : u i = a i-b i := by simp [u]
  obtain ⟨d,hd⟩ := h i
  let v := update u i d
  have hv : update v i ((m : ℤ) • d) = u := by
    rw [natCast_zsmul, ← hd, ← hu]
    exact (update_idem _ _ _).trans (update_eq_self i u)
  have vdi : v i = d := update_self _ _ _
  rw [← hv,f.map_update_smul,← vdi,update_eq_self]
  obtain ⟨k,hki,hak,hbk⟩ : ∃ k : I, k ≠ i ∧ m • a k = 0 ∧ m • b k = 0 := by
    by_cases hsi : s = i
    · exact ⟨t,fun hti => hst (hsi.trans hti.symm),ha.2,hb.2⟩
    · exact ⟨s,hsi,ha.1,hb.1⟩
  have hz : (m : ℤ) • v k = 0 := by
    rw [natCast_zsmul]
    change m • update u i d k = 0
    rw [update_of_ne hki]
    simp only [u, Finset.mem_univ, true_implies, Ne.symm hki, ite_false]
    split_ifs <;> assumption
  have hh := f.map_update_smul v k (m : ℤ) (v k)
  rw [update_eq_self] at hh
  rw [← hh,hz]
  exact f.map_coord_zero k (update_self _ _ _)

/-- A common modulus, computed from actual input orders, suffices to define
one additive operation despite the potentially unbounded orders of its inputs. -/
theorem two_anchors_variable_modulus (f : MultilinearMap ℤ A D)
    {s t : I} (hst : s ≠ t) (order : ∀ i, B i → ℕ)
    (hpos : ∀ i x, 0 < order i x) (trunc : (i : I) → ℕ → B i → A i)
    (hann : ∀ i, i = s ∨ i = t → ∀ (m : ℕ) (x : B i),
      0 < m → order i x ∣ m → order i x • trunc i m x = 0)
    (href : ∀ (i : I) (m n : ℕ) (x : B i), 0 < m → order i x ∣ m → m ∣ n →
      ∃ d, trunc i m x - trunc i n x = m • d)
    (hadd : ∀ (i : I) (m : ℕ) (x y : B i), 0 < m →
      order i x ∣ m → order i y ∣ m → order i (x+y) ∣ m →
      ∃ d, trunc i m (x+y) - (trunc i m x + trunc i m y) = m • d) :
    ∃ g : MultilinearMap ℤ B D, ∀ (x : ∀ i, B i) (m : ℕ),
      0 < m → (∀ i, order i (x i) ∣ m) → g x = f (fun i => trunc i m (x i)) := by
  let code (x : ∀ i, B i) := ∏ i, order i (x i)
  have hcode (x : ∀ i, B i) : 0 < code x := Finset.prod_pos (fun i _ => hpos i (x i))
  have hmcode (x : ∀ i, B i) (i : I) : order i (x i) ∣ code x :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let calcAt (x : ∀ i, B i) (m : ℕ) := f (fun i => trunc i m (x i))
  let G (x : ∀ i, B i) := calcAt x (code x)
  have annihilate (i : I) (hi : i = s ∨ i = t) {m n : ℕ} (x : B i)
      (hn : 0 < n) (hm : order i x ∣ m) (hmn : m ∣ n) : m • trunc i n x = 0 := by
    have hz := hann i hi n x hn (hm.trans hmn)
    obtain ⟨k,hk⟩ := hm
    rw [hk,mul_nsmul,hz,nsmul_zero]
  have refines (x : ∀ i, B i) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
      (hr : ∀ i, order i (x i) ∣ m) (hmn : m ∣ n) : calcAt x m = calcAt x n :=
    two_anchors_modular_replacement f m hst
      ⟨annihilate s (.inl rfl) (x s) hm (hr s) dvd_rfl,annihilate t (.inr rfl) (x t) hm (hr t) dvd_rfl⟩
      ⟨annihilate s (.inl rfl) (x s) hn (hr s) hmn,annihilate t (.inr rfl) (x t) hn (hr t) hmn⟩
      (fun i => href i m n (x i) hm (hr i) hmn)
  have evaluate (x : ∀ i, B i) (m : ℕ) (hm : 0 < m) (hr : ∀ i, order i (x i) ∣ m) :
      G x = calcAt x m := by
    have hd1 : code x ∣ code x * m := dvd_mul_right _ _
    have hd2 : m ∣ code x * m := dvd_mul_left _ _
    exact (refines x (hcode x) (Nat.mul_pos (hcode x) hm) (hmcode x) hd1).trans
      (refines x hm (Nat.mul_pos (hcode x) hm) hr hd2).symm
  have add (x : ∀ i, B i) (i : I) (a b : B i) :
      G (update x i (a+b)) = G (update x i a) + G (update x i b) := by
    let x₁ := update x i a
    let x₂ := update x i b
    let x₃ := update x i (a+b)
    let m := code x₁ * code x₂ * code x₃
    have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (hcode x₁) (hcode x₂)) (hcode x₃)
    have h₁ (j) : order j (x₁ j) ∣ m := (hmcode x₁ j).trans
      ((dvd_mul_right _ (code x₂)).trans (dvd_mul_right _ (code x₃)))
    have h₂ (j) : order j (x₂ j) ∣ m := (hmcode x₂ j).trans
      ((dvd_mul_left _ (code x₁)).trans (dvd_mul_right _ (code x₃)))
    have h₃ (j) : order j (x₃ j) ∣ m := (hmcode x₃ j).trans (dvd_mul_left _ (code x₁ * code x₂))
    change G x₃ = G x₁ + G x₂
    rw [evaluate x₃ m hm h₃,evaluate x₁ m hm h₁,evaluate x₂ m hm h₂]
    let v (j : I) := trunc j m (x j)
    have evalUpd (u : B i) : calcAt (update x i u) m = f (update v i (trunc i m u)) := by
      apply congrArg f
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [v,update_of_ne hj]
    change calcAt (update x i (a+b)) m = calcAt (update x i a) m + calcAt (update x i b) m
    rw [evalUpd,evalUpd,evalUpd,← f.map_update_add]
    let A₃ (j : I) := trunc j m (x₃ j)
    let A₄ := update v i (trunc i m a + trunc i m b)
    have eq₃ : update v i (trunc i m (a+b)) = A₃ := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [A₃,x₃]
      · simp [A₃,x₃,v,update_of_ne hj]
    rw [eq₃]
    change f A₃ = f A₄
    have h4 (j : I) (hj : j=s ∨ j=t) : m • A₄ j = 0 := by
      by_cases hi : j = i
      · subst j
        have p₁ : order i a ∣ m := by simpa [x₁] using h₁ i
        have p₂ : order i b ∣ m := by simpa [x₂] using h₂ i
        change m • update v i _ i = 0
        rw [update_self,nsmul_add,annihilate i hj a hm p₁ dvd_rfl,annihilate i hj b hm p₂ dvd_rfl,add_zero]
      · have p₁ : order j (x j) ∣ m := by simpa [x₁,update_of_ne hi] using h₁ j
        change m • update v i _ j = 0
        rw [update_of_ne hi]
        exact annihilate j hj (x j) hm p₁ dvd_rfl
    apply two_anchors_modular_replacement f m hst
      ⟨annihilate s (.inl rfl) _ hm (h₃ s) dvd_rfl,annihilate t (.inr rfl) _ hm (h₃ t) dvd_rfl⟩
      ⟨h4 s (.inl rfl),h4 t (.inr rfl)⟩
    intro j
    by_cases hi : j=i
    · subst j
      change ∃ d, trunc i m (x₃ i) - update v i _ i = m • d
      rw [update_self,show x₃ i = a+b from update_self _ _ _]
      exact hadd i m a b hm (by simpa [x₁] using h₁ i) (by simpa [x₂] using h₂ i)
        (by simpa [x₃] using h₃ i)
    · refine ⟨0,?_⟩
      change trunc j m (update x i (a+b) j) - update v i _ j = m • 0
      simp [v,update_of_ne hi]
  let dec : DecidableEq I := inferInstance
  let g : MultilinearMap ℤ B D :=
    { toFun := G
      map_update_add' := by
        intro inst x i a b
        have e : inst = dec := Subsingleton.elim _ _
        cases e
        exact add x i a b
      map_update_smul' := by
        intro inst x i c a
        have e : inst = dec := Subsingleton.elim _ _
        cases e
        let u : B i →+ D := AddMonoidHom.mk' (fun y => G (update x i y)) (add x i)
        exact map_zsmul u c a }
  exact ⟨g,evaluate⟩



omit [LinearOrder I] in
theorem measurable_from_variable_modulus [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] [MeasurableSpace D]
    (f : MultilinearMap ℤ A D) (hf : Measurable f)
    (order : ∀ i, B i → ℕ) (hpos : ∀ i x, 0 < order i x)
    (horder : ∀ i, Measurable (order i)) (trunc : (i : I) → ℕ → B i → A i)
    (htrunc : ∀ i m, Measurable (trunc i m)) (g : MultilinearMap ℤ B D)
    (hg : ∀ (x : ∀ i, B i) (m : ℕ),
      0 < m → (∀ i, order i (x i) ∣ m) → g x = f (fun i => trunc i m (x i))) :
    Measurable g := by
  let code (x : ∀ i, B i) := ∏ i, order i (x i)
  have hC : Measurable code := by
    apply LevelDivision.measurable_countable_finset_prod
    exact fun i _ => (horder i).comp (measurable_pi_apply i)
  let h (m : ℕ) (x : ∀ i, B i) := f (fun i => trunc i m (x i))
  have hM (m : ℕ) : Measurable (h m) :=
    hf.comp (Measurable.of_eval fun i => (htrunc i m).comp (measurable_pi_apply i))
  have e : ⇑g = fun x => h (code x) x := by
    funext x
    exact hg x (code x) (Finset.prod_pos (fun i _ => hpos i (x i)))
      (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [e]
  exact LevelDivision.Code.measurable_countable_cases code hC h hM

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.two_anchors_modular_replacement

#print axioms InvariantsUniversality.BorelTensors.two_anchors_variable_modulus
#print axioms InvariantsUniversality.BorelTensors.measurable_from_variable_modulus
