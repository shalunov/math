import Ground1645
import ExactTransfer1631
import DecoderAPI1645

/-! A supplementary simultaneous fixed-palette form. The index type J
    counts the tables. The arity stays finite. A single list index and a
    single family of axis labels must serve all the tables at once. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 EastonBV EastonBV.Name
universe u

/-- There are no decoder indices in the domain of a label. -/
def simultaneousSystem (a : Cardinal.{u}) (n : ℕ) (J : Type u) : IU1631.System.{u} where
  decoder := J
  label := Axis.{u} (n+2)
  site _ := Axis.{u} (n+2) → Color a
  domain _ := Color a
  slot _ := Axis.{u} (n+2)
  used _ := inferInstance
  owner _ i := i
  project _ i x := x i

abbrev simultaneousValue (κ a : Cardinal.{u}) : Cardinal.{u} :=
  if a ≤ ℵ₁ then 1 else Order.succ κ

structure Simultaneous (B : Type u) [CompleteBooleanAlgebra B] (κ a : Cardinal.{u})
    (n : ℕ) (J : Type u) : Prop where
  ground : (simultaneousSystem a n J).v κ = ↑(simultaneousValue κ a)
  lists : ∀ τ : Ordinal.{u}, ∀ p : B, ⊥ < p →
    (p ≤ (simultaneousSystem a n J).listTruth B κ τ ↔
      tableCover (fun _ : Axis.{u} (n+2) => Color a) κ τ)
  numbers : ∀ p : B, ⊥ < p →
    (simultaneousSystem a n J).extensionNumber κ p = ↑(simultaneousValue κ a) ∧
    (simultaneousSystem a n J).familyNumber κ p = ↑(simultaneousValue κ a)
  preserved : (cardinalCollapseTruth (simultaneousValue κ a) : B) = ⊥
  least : (simultaneousSystem a n J).leastTruth B κ (simultaneousValue κ a) = ⊤
  witness : ∃ L : Name B,
    (simultaneousSystem a n J).coversTruth κ (simultaneousValue κ a).ord L = ⊤
  family : (simultaneousSystem a n J).familyTruth B κ (simultaneousValue κ a) = ⊤
  shorter : ∀ τ : Ordinal.{u}, τ < (simultaneousValue κ a).ord →
    (simultaneousSystem a n J).listTruth B κ τ = ⊥
  smallerFamilies : ∀ μ : Cardinal.{u}, μ < simultaneousValue κ a →
    (simultaneousSystem a n J).familyTruth B κ μ = ⊥

/-- Pack one J-vector per tuple. Projection at a single decoder recovers
    the reverse inequality, without changing the length of the list. -/
theorem simultaneous_ground_iff {κ a : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hc : κ ^ ℵ₀ = κ) (n : ℕ) (J : Type u) [Nonempty J] [Countable J]
    (τ : Ordinal.{u}) :
    (simultaneousSystem a n J).ground κ τ ↔
      tableCover (fun _ : Axis.{u} (n+2) => Color a) κ τ := by
  constructor
  · rintro ⟨L, hL⟩
    let j := Classical.arbitrary J
    refine ⟨fun t => L t j, fun A => ?_⟩
    obtain ⟨t,f,hf⟩ := hL (fun z => A z.2)
    exact ⟨t, fun i x => f ⟨i,x⟩, fun x => hf ⟨j,x⟩⟩
  · rintro ⟨L, hL⟩
    have hsize : #(J → Color κ) ≤ #(Color κ) := by
      rw [mk_arrow, lift_id, lift_id, mk_ord_toType]
      exact (power_le_power_left (aleph0_pos.trans_le hk).ne' mk_le_aleph0).trans_eq hc
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
    let _ : Nonempty (Color κ) := colorNonempty hk
    let d := Function.invFun e
    have hd (v : J → Color κ) : d (e v) = v := Function.leftInverse_invFun e.injective v
    refine ⟨fun t j x => d (L t x) j, fun A => ?_⟩
    let G := fun x : Axis.{u} (n+2) → Color a => e (fun j => A ⟨j,x⟩)
    obtain ⟨t,f,hf⟩ := hL G
    refine ⟨t, fun y => f y.1 y.2, ?_⟩
    rintro ⟨j,x⟩
    change A ⟨j,x⟩ = d (L t (fun i => f i (x i))) j
    rw [← hf x]
    exact (congrFun (hd (fun l => A ⟨l,x⟩)) j).symm

theorem simultaneous_ground {κ a : Cardinal.{u}} (h : Arithmetic κ)
    (n : ℕ) (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (J : Type u) [Nonempty J] [Countable J] :
    (simultaneousSystem a n J).v κ = ↑(simultaneousValue κ a) := by
  let X := fun _ : Axis.{u} (n+2) => Color a
  have eq : (simultaneousSystem a n J).ground κ = (table X).ground κ :=
    funext fun τ => propext ((simultaneous_ground_iff h.infinite h.countable n J τ).trans
      (table_iff X).symm)
  exact (congrArg IU1631.System.number eq).trans (groundFixed h n ha hak)

theorem simultaneous {B : Type u} [CompleteBooleanAlgebra B] {κ a : Cardinal.{u}}
    (h : Arithmetic κ) (tr : IU1631.Result B κ) (n : ℕ) (ha : ℵ₀ ≤ a) (hak : a ≤ κ)
    (J : Type u) [Nonempty J] [Countable J] : Simultaneous B κ a n J := by
  have hg := simultaneous_ground h n ha hak J
  have hx := tr.systems (simultaneousSystem a n J)
  obtain ⟨_,hp,hl,hf,hs⟩ := hx.attained _ hg
  refine ⟨hg, fun τ p hpos => (hx.lists τ p hpos).trans
    (simultaneous_ground_iff h.infinite h.countable n J τ), ?_, hp, hl,
    hx.ascend _ (IU1631.System.v_spec hg).1, hf, hs, ?_⟩
  · intro p hpos
    exact ⟨(hx.equality p hpos).1.trans hg, (hx.equality p hpos).2.trans hg⟩
  · intro μ hμ
    exact (hx.sets μ).trans (hs _ (ord_lt_ord.mpr hμ))

end IU1645
end

#print axioms IU1645.simultaneous_ground_iff
#print axioms IU1645.simultaneous_ground
#print axioms IU1645.simultaneous
