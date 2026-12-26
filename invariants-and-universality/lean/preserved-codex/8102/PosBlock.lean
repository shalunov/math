import PosRel
import PosSmall

open Set MeasureTheory
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {D : Small X} {E : ∀ i, Setoid (X i)} {A B C : Set ℕ}

def Erg (D : Small X) (E : ∀ i, Setoid (X i)) (A : Set ℕ) :=
  ∀ S : Set (Part X A), MeasurableSet S → Inv E S → D.N A S ∨ D.N A Sᶜ

omit [∀ i, MeasurableSpace (X i)] in
theorem q_join (e : A = B ∪ C) (d : Disjoint B C)
    {u u' : Part X B} {v v' : Part X C} (hu : q E u = q E u') (hv : q E v = q E v') :
    q E ((cut e d).symm (u,v)) = q E ((cut e d).symm (u',v')) := by
  let c := cut (X := X) e d
  have h₁ : q E (c (c.symm (u,v))).1 = q E (c (c.symm (u',v'))).1 := by
    rw [c.apply_symm_apply, c.apply_symm_apply]
    exact hu
  have h₂ : q E (c (c.symm (u,v))).2 = q E (c (c.symm (u',v'))).2 := by
    rw [c.apply_symm_apply, c.apply_symm_apply]
    exact hv
  funext i
  rcases (show i.val ∈ B ∪ C by rw [← e]; exact i.property) with h|h
  · exact congrFun h₁ ⟨i.val, h⟩
  · exact congrFun h₂ ⟨i.val, h⟩

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

/-- Apply ergodicity first to the section test and then to the sections themselves. -/
theorem erg_split (e : A = B ∪ C) (d : Disjoint B C) (hb : Erg D E B) (hc : Erg D E C) :
    Erg D E A := by
  intro S hs hS
  let c := cut (X := X) e d
  let T := c.symm ⁻¹' S
  have ht : MeasurableSet T := c.symm.measurable hs
  have he : c ⁻¹' T = S := by ext x; simp [T]
  have inv (x : Part X B) : Inv E {y | (x,y) ∈ T} :=
    fun _ _ hy => hS (q_join e d (rfl : q E x = q E x) hy)
  have inv' : Inv E {x | ¬ D.N C {y | (x,y) ∈ T}} := by
    intro x x' hx h h'
    exact h (D.mono (fun y => hS (q_join e d hx (rfl : q E y = q E y))) h')
  obtain ⟨hm,hr⟩ := D.sec e d ht
  rw [← he]
  rcases hb _ hm inv' with h|h
  · exact Or.inl (hr.mpr h)
  · right
    rw [← preimage_compl]
    apply (D.sec e d ht.compl).2.mpr
    apply D.mono _ h
    intro x hx hn
    exact hx ((hc _ (measurable_prodMk_left ht) (inv x)).resolve_left hn)

theorem erg_finite (a : A.Finite) (erg : ∀ i ∈ A, Erg D E {i}) : Erg D E A := by
  induction A, a using Set.Finite.induction_on with
  | empty =>
    intro S _ _
    rcases eq_empty_or_nonempty S with rfl|⟨x,hx⟩
    · exact Or.inl (D.empty _)
    · have hs : S = univ := eq_univ_of_forall fun y => by
        have h : y = x := by funext i; exact False.elim i.property
        exact h.symm ▸ hx
      rw [hs, compl_univ]
      exact Or.inr (D.empty _)
  | @insert i A hi _ ih =>
    exact erg_split singleton_union.symm (disjoint_singleton_left.mpr hi)
      (erg i (mem_insert i A)) (ih fun j hj => erg j (mem_insert_of_mem i hj))

/-- The saturation contains its source. This is the only null-set comparison needed. -/
theorem saturate (b : CBE E) (a : A.Finite) (erg : ∀ i ∈ A, Erg D E {i})
    {S : Set (Part X A)} (hs : MeasurableSet S) (hp : ¬ D.N A S) : D.N A (sat E S)ᶜ :=
  (erg_finite a erg _ (b.sat_borel a hs) (inv_sat S)).resolve_left
    (fun h => hp (D.mono (T := sat E S) (fun x hx => ⟨x,rfl,hx⟩) h))

omit [∀ i, PolishSpace (X i)] in
/-- Transport single-coordinate ergodicity along evaluation at the unique index. -/
theorem erg_single {i : ℕ} {N : Set (X i) → Prop}
    (hN : ∀ S : Set (X i), MeasurableSet S →
      (D.N {i} {x | x ⟨i, mem_singleton i⟩ ∈ S} ↔ N S))
    (h : ∀ S : Set (X i), MeasurableSet S →
      (∀ x y, (E i).r x y → x ∈ S → y ∈ S) → N S ∨ N Sᶜ) : Erg D E {i} := by
  intro S hs hS
  let f : Part X {i} ≃ₜ X i := Homeomorph.piUnique (fun j : ({i} : Set ℕ) => X j.val)
  let T := f.symm ⁻¹' S
  have ht : MeasurableSet T := f.symm.measurable hs
  have hi : ∀ x y, (E i).r x y → x ∈ T → y ∈ T := by
    intro x y hxy
    apply hS
    apply q_eq.mpr
    rintro ⟨j,hj⟩
    obtain rfl := mem_singleton_iff.mp hj
    change (E j).r (f (f.symm x)) (f (f.symm y))
    simpa using hxy
  have he : f ⁻¹' T = S := by ext x; simp [T]
  rw [← he, ← preimage_compl]
  exact (h T ht hi).imp (hN T ht).mpr (hN Tᶜ ht.compl).mpr

theorem ms_erg (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {i : ℕ}
    (h : ∀ S : Set (X i), MeasurableSet S →
      (∀ x y, (E i).r x y → x ∈ S → y ∈ S) → μ i S = 0 ∨ μ i Sᶜ = 0) :
    Erg (msSmall μ) E {i} := by
  apply erg_single (N := fun S => μ i S = 0) _ h
  intro S hs
  rw [← law_single μ i, Measure.map_apply (by fun_prop) hs]
  rfl

theorem cat_erg [∀ i, Nonempty (X i)] {i : ℕ}
    (h : ∀ S : Set (X i), MeasurableSet S →
      (∀ x y, (E i).r x y → x ∈ S → y ∈ S) → IsMeagre S ∨ IsMeagre Sᶜ) :
    Erg (catSmall X) E {i} :=
  erg_single (N := IsMeagre) (fun S _ => cat_single i S) h

#print axioms q_join
#print axioms erg_split
#print axioms erg_finite
#print axioms saturate
#print axioms erg_single
#print axioms ms_erg
#print axioms cat_erg

end FD
