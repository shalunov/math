import IUPrintedCentralDeletionExtension1591

/-! The whole-block group class. The kernel is unmarked and unrestricted in size.
    Index n corresponds to printed c = n+1. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

def Generators (μ : Cardinal.{u}) (Q : Type u) [Group Q] : Prop :=
  ∃ (J B : Type u) (g : J → Q) (b : J → B),
    Subgroup.closure (Set.range g) = ⊤ ∧
    (∀ i, ∃ d : Q →* Q, ∀ j, d (g j) = if b j = i then 1 else g j) ∧
    ∀ i, #{j | b j = i} ≤ μ

def Class (T : Set Law) (n : ℕ) (μ : Cardinal.{u}) (G : Type u) [Group G] : Prop :=
  Models T G ∧ ∃ (C : Subgroup G), ∃ (hC : C ≤ Subgroup.center G),
    let _ : C.Normal := Subgroup.normal_of_le_center hC
    centralLayer (G ⧸ C) n = ⊥ ∧ Generators μ (G ⧸ C)

def Budget (T : Set Law) (n : ℕ) (μ a b q : Cardinal.{u}) (internal : Bool) : Prop :=
  ∃ (J : Type u) (H : J → Type u) (GH : ∀ j, Group (H j)),
    let _ := GH
    #J ≤ q ∧
      (∀ j, #(H j) ≤ b ∧ (internal = true → Class T n μ (H j))) ∧
      ∀ (G : Type u) [Group G], #G ≤ a → Class T n μ G →
        ∃ j, ∃ f : G →* H j, Function.Injective f

def BorelHost (T : Set Law) (n : ℕ) (internal : Bool) : Prop :=
  ∃ B : BorelGroupHost.{0}, (internal = true → Class T n ℵ₀ B.carrier) ∧
    ∀ (G : Type) [Group G], #G ≤ continuum → Class T n ℵ₀ G →
      ∃ f : G →* B.carrier, Function.Injective f

variable {T : Set Law} {n : ℕ} {μ a b q : Cardinal.{u}}

theorem singleton_inclusion (hμ : ℵ₀ ≤ μ) {G : Type u} [Group G]
    (hG : CentralDeletionClass T n G) : Class T n μ G := by
  obtain ⟨ht,C,hC,hk,I,d,⟨D⟩⟩ := hG
  let _ := d
  let _ : C.Normal := Subgroup.normal_of_le_center hC
  refine ⟨ht,C,hC,hk,I,I,D.gen,id,D.genTop,?_,?_⟩
  · intro i
    refine ⟨D.drop i, fun j => ?_⟩
    rw [D.readDrop]
    by_cases e : j = i <;> simp [e]
  · intro i
    have : Subsingleton {j : I | id j = i} :=
      ⟨fun j k => Subtype.ext (j.property.trans k.property.symm)⟩
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans hμ

theorem arbitrary_lower (hμ : ℵ₀ ≤ μ) (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥)
    {internal : Bool} (h : Budget T n μ a b q internal) :
    ArrayNumber (n+1) a b Bitslot.{u} ≤ q := by
  obtain ⟨J,H,GH,hJ,hsize,hcover⟩ := h
  let _ := GH
  apply deletionClass_arbitrary_binary_lower ha hab hBound hExact (internal := false)
  exact ⟨J,H,GH,hJ,fun j => ⟨(hsize j).1, by simp⟩,
    fun G _ hG hG' => hcover G hG (singleton_inclusion hμ hG')⟩

theorem Borel_external (h : BorelHost T n true) : BorelHost T n false :=
  let ⟨B,_,hB⟩ := h
  ⟨B, by simp, hB⟩

theorem Borel_kunen (hn : 1 ≤ n)
    (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥)
    (h : BorelHost T n false) : Kunen ℝ := by
  obtain ⟨B,_,hB⟩ := h
  exact (deletionClass_exact_Borel T hn hBound hExact).2.mpr
    ⟨B,fun G _ hG hG' => hB G hG (singleton_inclusion le_rfl hG')⟩

#print axioms singleton_inclusion
#print axioms arbitrary_lower
#print axioms Borel_external
#print axioms Borel_kunen
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

