import RealizeArrow1639

/-! Exact comparisons for every budget, both host classes and every code
in an ordinary realization. Covers quantifies over every multiplication
graph, without a parameter furnishing a list of old guests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}}

theorem prop_covers {J : Type u} (R : ℕ → Prop) (H : J → Table κ Prop) :
    Covers ⊤ κ R H ↔
    ∀ A : Table κ Prop, modelTest R A → ∃ j F, arrowTest A (H j) F := by
  simp only [Covers, top_inf_eq, iSup_Prop_eq]
  rfl

theorem ordinary_family (t : Bool) (R : ℕ → Prop) (q : Cardinal.{u}) :
    Family t ⊤ κ R q ↔ HasFamily t κ (equations R) q := by
  constructor
  · rintro ⟨J,H,hJ,hg,hi,hcov⟩
    choose Y inst s hs using fun j => realize (H j) (hg j trivial)
    refine ⟨J,Y,inst,hJ,fun j => (mk_le_of_injective (s j).injective).trans_eq (mk_ord_toType κ),
      fun ht j => (code_model R (s j)).mp ?_,?_⟩
    · rw [hs j]
      exact hi ht j trivial
    · intro G _ hG hE
      let a := toOrdinalSlots hG
      obtain ⟨j,F,hF⟩ := (prop_covers R H).mp hcov (guestCode a) ((code_model R a).mpr hE)
      rw [← hs j] at hF
      exact ⟨j,(realize_arrow a (s j)).mp ⟨F,hF⟩⟩
  · rintro ⟨J,Y,inst,hJ,hY,hi,hcov⟩
    let s (j : J) := toOrdinalSlots (hY j)
    let H (j : J) : Table κ Prop := guestCode (s j)
    refine ⟨J,H,hJ,fun j _ => code_group (s j),
      fun ht j _ => (code_model R (s j)).mpr (hi ht j),(prop_covers R H).mpr ?_⟩
    intro A ha
    obtain ⟨G,g,a,rfl⟩ := realize A (show groupTest A from ha.1)
    obtain ⟨j,hj⟩ := hcov G ((mk_le_of_injective a.injective).trans_eq (mk_ord_toType κ))
      ((code_model R a).mp ha)
    exact ⟨j,(realize_arrow a (s j)).mpr hj⟩

theorem ordinary_number (t : Bool) (R : ℕ → Prop) :
    number t ⊤ κ R = joint t κ (equations R) := by
  exact congrArg sInf (Set.ext fun q => ordinary_family t R q)

def Exact (κ : Cardinal.{u}) (R : ℕ → Prop) (q : Cardinal.{u}) : Prop :=
  SharpAt κ (equations R) q ∧ ∀ t : Bool,
    IsLeast {r | Family t ⊤ κ R r} q ∧ number t ⊤ κ R = q ∧ joint t κ (equations R) = q

theorem exact_of_sharp {R : ℕ → Prop} {q : Cardinal.{u}}
    (h : SharpAt κ (equations R) q) : Exact κ R q := by
  refine ⟨h,fun t => ?_⟩
  have he : {r | Family t ⊤ κ R r} = {r | HasFamily t κ (equations R) r} :=
    Set.ext fun r => ordinary_family t R r
  rw [he,ordinary_number]
  exact ⟨h.minimum t,(h.minimum t).csInf_eq,(h.minimum t).csInf_eq⟩

/-- The classification of the joint minima of the literal graph tests.
All names are read in one two-valued universe with its own arithmetic. -/
theorem ordinary_rows (hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    (hu : ArrayNumber 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{u} = ℵ_ 3) :
    (ℵ_ 2 : Cardinal.{u}) < 2 ^ ℵ₀ ∧ ∀ R : ℕ → Prop,
      Exact (ℵ_ 2 : Cardinal.{u}) R (value (equations R)) ∧
      (AbelianLaw.{u} (equations R) → Exact (ℵ_ 2 : Cardinal.{u}) R 1) ∧
      (GroupLaw.{u} (equations R) → ¬AbelianLaw.{u} (equations R) →
        Exact (ℵ_ 2 : Cardinal.{u}) R (ℵ_ 3)) ∧
      (¬GroupLaw.{u} (equations R) → Exact (ℵ_ 2 : Cardinal.{u}) R (ℵ_ 4)) := by
  obtain ⟨h,hs⟩ := rows hc hp hq L hu
  refine ⟨h,fun R => ?_⟩
  obtain ⟨a,b,c⟩ := hs (equations R)
  exact ⟨exact_of_sharp (all_varieties hc hp hq L hu _).1,
    fun ha => exact_of_sharp (a ha),fun hl hn => exact_of_sharp (b hl hn),
    fun hn => exact_of_sharp (c hn)⟩
end IU1639.NamedGroup
