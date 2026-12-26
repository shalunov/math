import IU1075From1077

/-! Row shifts on the honest countable family of regular orbits. -/
namespace IU1075.Rows
noncomputable section
open IU1077 Function MeasureTheory Measure Set Filter
open scoped Classical
variable {G D : Type} [Group G] [Group D]

abbrev Tape (G : Type) := Shots (G × ℕ)
abbrev Double (G : Type) := Pair (G × ℕ)

def row (g : G) (x : Tape G) (a : G × ℕ) := x (g⁻¹ * a.1,a.2)
def both (g : G) : Double G → Double G := Prod.map (row g) (row g)

@[simp] theorem row_one (x : Tape G) : row 1 x = x := by
  funext a
  simp [row]

theorem row_mul (g h : G) (x : Tape G) : row (g*h) x = row g (row h x) := by
  funext a
  simp [row,mul_assoc]

theorem both_mul (g h : G) (x : Double G) : both (g*h) x = both g (both h x) :=
  Prod.ext (row_mul _ _ _) (row_mul _ _ _)

theorem row_mp (g : G) : MeasurePreserving (row g) (fair (G × ℕ)) (fair (G × ℕ)) := by
  have inj : Injective (fun a : G × ℕ => (g⁻¹ * a.1,a.2)) := by
    rintro ⟨x,n⟩ ⟨y,m⟩ h
    simpa using h
  exact ⟨measurable_pi_iff.mpr fun a => measurable_pi_apply (g⁻¹ * a.1,a.2),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : G × ℕ => coin) inj⟩

theorem both_mp (g : G) : MeasurePreserving (both g) (pairs (G × ℕ)) (pairs (G × ℕ)) :=
  (row_mp g).prod (row_mp g)

theorem separate_rows (H : Subgroup G) [Infinite H] (s : Finset (G × ℕ)) :
    ∃ g ∈ H, Disjoint s (s.image fun a => (g⁻¹ * a.1,a.2)) := by
  obtain ⟨g,hg,h⟩ := separate_coordinates H (s.image Prod.fst)
  refine ⟨g,hg,Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hb
  exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ ha)
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb'))

theorem ergodic_inl {L : Type} [Group L] [Infinite D] (i : D →* G) (hi : Injective i)
    (R : Set (Pair (G × L))) (m : MeasurableSet R)
    (h : ∀ d, ∀ᵐ x ∂pairs (G × L), x ∈ R ↔
      ((fun a : G × L => x.1 ((i d)⁻¹ * a.1,a.2)),(fun a => x.2 ((i d)⁻¹ * a.1,a.2))) ∈ R) :
    pairs (G × L) R = 0 ∨ pairs (G × L) Rᶜ = 0 := by
  let j : D →* G × L := (MonoidHom.inl G L).comp i
  have inj : Injective j := by
    intro d e he
    have hde := congrArg Prod.fst he
    exact hi hde
  refine ergodic_two j inj R m ?_
  intro d
  have e (x : Shots (G × L)) : shift (j d) x = (fun a => x ((i d)⁻¹ * a.1,a.2)) := by
    funext a
    change x ((i d)⁻¹ * a.1, (1 : L)⁻¹ * a.2) = x ((i d)⁻¹ * a.1,a.2)
    rw [inv_one,one_mul]
  filter_upwards [h d] with x hx
  simp only [simultaneous,Prod.map,e]
  exact hx

/-- Restrict the product shift along d ↦ (i d,1). The auxiliary group
on the lane labels is used only here. No row shift changes a label. -/
theorem ergodic [Infinite D] (i : D →* G) (hi : Injective i)
    (R : Set (Double G)) (m : MeasurableSet R)
    (h : ∀ d, ∀ᵐ x ∂pairs (G × ℕ), x ∈ R ↔ both (i d) x ∈ R) :
    pairs (G × ℕ) R = 0 ∨ pairs (G × ℕ) Rᶜ = 0 := by
  let : Group ℕ := ((Denumerable.eqv ℤ).symm.trans Multiplicative.ofAdd).group
  exact ergodic_inl i hi R m h

def maskBits (A : Set (Tape G)) (z : Tape G) (a : G × ℕ) :=
  if row a.1⁻¹ z ∈ A then z a else false

def blend (A : Set (Tape G)) (p : Double G) := IU1077.xor (maskBits A (delta p)) p.1

theorem blend_mp {A : Set (Tape G)} (ma : MeasurableSet A) :
    MeasurePreserving (blend A) (pairs (G × ℕ)) (fair (G × ℕ)) := by
  have m : Measurable (maskBits A) := measurable_pi_iff.mpr fun a =>
    Measurable.ite ((row_mp a.1⁻¹).measurable ma) (measurable_pi_apply a) measurable_const
  have sw : MeasurePreserving Prod.swap (pairs (G × ℕ)) (pairs (G × ℕ)) := measurePreserving_swap
  exact measurePreserving_snd.comp ((shear m).comp (sw.comp (shear measurable_id)))

theorem blend_empty : blend (∅ : Set (Tape G)) = Prod.fst := by
  funext p a
  simp [blend,IU1077.xor,maskBits]

theorem blend_all : blend (univ : Set (Tape G)) = Prod.snd := by
  funext p a
  simp only [blend,IU1077.xor,maskBits,delta,mem_univ,ite_true]
  cases p.1 a <;> cases p.2 a <;> rfl

theorem blend_row (A : Set (Tape G)) (p : Double G) (g : G) :
    blend A (both g p) = row g (blend A p) := by
  have hd : delta (both g p) = row g (delta p) := rfl
  funext a
  change ((if row a.1⁻¹ (delta (both g p)) ∈ A then
    delta (both g p) a else false) ^^ p.1 (g⁻¹ * a.1,a.2)) = _
  rw [hd,← row_mul]
  simp only [blend,IU1077.xor,maskBits,row,mul_inv_rev,inv_inv]

theorem blend_step (A B : Set (Tape G)) (mb : MeasurableSet B) (a : G × ℕ) :
    (pairs (G × ℕ)).real {p | blend (B ∪ A) p a ≠ blend A p a} ≤ (fair (G × ℕ)).real B := by
  have mp := (row_mp a.1⁻¹).comp (delta_preserves (G × ℕ))
  rw [← mp.measureReal_preimage mb.nullMeasurableSet]
  refine measureReal_mono ?_
  intro p hp
  by_contra h
  change row a.1⁻¹ (delta p) ∉ B at h
  apply hp
  simp only [blend,IU1077.xor,maskBits,mem_union,h,false_or]

end
end IU1075.Rows
