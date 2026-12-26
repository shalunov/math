import IU1077Free

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Set MeasureTheory Filter
variable {D A X : Type} [Group D] [Countable D]
  [Group A] [Countable A] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction A X] [MeasurableConstSMul A X]

omit [Group D] in
/-- Total enumeration with a fixed default. Every input over the target orbit
is present, even when a particular point in that orbit has no preimage. -/
theorem enumerate_orbit (u : Tape D → X) (mu : Measurable u)
    (cu : ∀ y, {x | u x = y}.Countable) :
    ∃ l : ℕ → X → Tape D, (∀ n, Measurable (l n)) ∧
      ∀ (a : A) x, ∃ n, l n (a • u x) = x := by
  let z : Tape D := fun _ => false
  let R := {p : X × Tape D | p.2 = z ∨ ∃ a : A, u p.2 = a • p.1}
  have mR : MeasurableSet R := by
    have he : R = {p | p.2 = z} ∪ ⋃ a : A, {p | u p.2 = a • p.1} := by
      ext p
      simp [R]
    rw [he]
    exact (measurableSet_eq_fun measurable_snd measurable_const).union
      (MeasurableSet.iUnion fun a => measurableSet_eq_fun (mu.comp measurable_snd)
        (measurable_fst.const_smul a))
  have cR (y : X) : {x | (y,x) ∈ R}.Countable := by
    apply ((countable_singleton z).union (countable_iUnion fun a : A => cu (a • y))).mono
    intro x hx
    exact Or.imp_right (fun h => mem_iUnion.mpr h) hx
  obtain ⟨l,ml,hl⟩ := LusinNovikov.exists_total_borel_enumerator mR cR
    (fun _ => ⟨z,Or.inl rfl⟩)
  exact ⟨l,ml,fun a x => (hl _ _).mp (Or.inr ⟨a⁻¹,(inv_smul_smul _ _).symm⟩)⟩

/-- Select a point of the source orbit in a way that depends only on the
source orbit and the translated target point, then read the unique free word. -/
theorem read_words [Infinite D] (e : F₂ →* Probe D) (he : Injective e)
    (h1 : ∀ w, (e w).1 = 1) (u : Tape D → X) (mu : Measurable u)
    (cu : ∀ y, {x | u x = y}.Countable) :
    ∃ r : A → Tape D → F₂, (∀ a w, MeasurableSet {x | r a x = w}) ∧
      ∀ᵐ x ∂fair (Probe D), ∀ (g : F₂) (b : A), b • u x = u (shift (e g) x) →
        ∀ a, r a (shift (e g) x) = g * r (a*b) x := by
  obtain ⟨l,ml,hl⟩ := enumerate_orbit (A := A) u mu cu
  let R (a : A) (x : Tape D) (n : ℕ) :=
    ∃ w : F₂, shift (e w⁻¹) x = l n (a • u x)
  have hR (a : A) (x : Tape D) : ∃ n, R a x n := by
    obtain ⟨n,hn⟩ := hl a x
    exact ⟨n,1,by rw [hn,inv_one,map_one,shift_one]⟩
  let k (a : A) (x : Tape D) := Nat.find (hR a x)
  have mk (a : A) : Measurable (k a) := by
    apply measurable_find (hR a)
    intro n
    unfold R
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun w =>
      measurableSet_eq_fun (shift_measurable _) ((ml n).comp (mu.const_smul a))
  let z (a : A) (x : Tape D) := l (k a x) (a • u x)
  have mz (a : A) : Measurable (z a) := by
    have hh : Measurable (fun p : X × ℕ => l p.2 p.1) :=
      measurable_from_prod_countable_left ml
    exact hh.comp ((mu.const_smul a).prodMk (mk a))
  have sel (a : A) := select_borel (fun x w => shift (e w⁻¹) x = z a x)
    (fun _ => measurableSet_eq_fun (shift_measurable _) (mz a)) (fun x => Nat.find_spec (hR a x))
  choose r mr hr using sel
  refine ⟨r,mr,?_⟩
  filter_upwards [free_probe e he h1] with x hx
  intro g b hb a
  have hr' (n : ℕ) : R a (shift (e g) x) n ↔ R (a*b) x n := by
    unfold R
    rw [← hb,mul_smul]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨g⁻¹*w,by rw [mul_inv_rev,inv_inv,map_mul,shift_mul,hw]⟩
    rintro ⟨w,hw⟩
    exact ⟨g*w,by rw [mul_inv_rev,map_mul,shift_mul,← shift_mul (e g⁻¹),map_inv e g,
      inv_mul_cancel,shift_one,hw]⟩
  have hk : k a (shift (e g) x) = k (a*b) x := Nat.find_congr' (fun {n} => hr' n)
  have hz : z a (shift (e g) x) = z (a*b) x := by unfold z; rw [hk,← hb,mul_smul]
  have hinj : Injective (fun w : F₂ => shift (e w⁻¹) x) := by
    intro v w h
    have hg := hx (w * v⁻¹) (by
      rw [map_mul,shift_mul,show shift (e v⁻¹) x = shift (e w⁻¹) x from h,
        ← shift_mul,map_inv,mul_inv_cancel,shift_one])
    exact (mul_inv_eq_one.mp hg).symm
  apply mul_left_cancel (a := g⁻¹)
  rw [inv_mul_cancel_left]
  apply hinj
  dsimp only
  rw [mul_inv_rev,inv_inv,map_mul,shift_mul,hr,hz,hr]

end
end IU1077
