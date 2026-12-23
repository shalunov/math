module
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.EventualSCH
noncomputable section

abbrev OrdCarrier (κ : Cardinal.{u}) := κ.ord.ToType

theorem initial_segment_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (j : OrdCarrier κ) :
    Cardinal.mk (Set.Iic j) < κ := by
  have hC : Cardinal.mk (OrdCarrier κ) = κ := Cardinal.mk_ord_toType κ
  exact (Cardinal.mk_Iic_lt j (by rw [hC,Ordinal.type_toType]) (hC.symm ▸ hκ)).trans_eq hC

theorem lower_power {a θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) : a ≤ a ^ θ := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_le
  calc
    a = a ^ (1 : Cardinal.{u}) := (Cardinal.power_one a).symm
    _ ≤ a ^ θ := Cardinal.power_le_power_left ha (Cardinal.one_le_aleph0.trans hθ)

theorem bounded_succ_power {p θ : Cardinal.{u}} (hp : ℵ₀ ≤ p) (hθ : ℵ₀ ≤ θ)
    (hθb : θ < Order.succ p) (hPrev : p ^ θ ≤ Order.succ p) :
    (Order.succ p) ^ θ = Order.succ p := by
  let b := Order.succ p
  let C := OrdCarrier b
  let X := θ.out
  have hb : ℵ₀ ≤ b := hp.trans (Order.le_succ p)
  have bounds (f : X → C) : ∃ j : C, ∀ x, f x ≤ j := by
    by_contra! h
    have hR : IsCofinal (Set.range f) := by
      intro j
      obtain ⟨i,hi⟩ := h j
      exact ⟨f i,⟨i,rfl⟩,(lt_of_not_ge hi).le⟩
    have hCard : Order.cof C ≤ θ := (Order.cof_le hR).trans
      (Cardinal.mk_range_le.trans_eq (Cardinal.mk_out θ))
    have hReg : Order.cof C = b :=
      (Ordinal.cof_toType b.ord).trans (Cardinal.isRegular_succ hp).cof_ord
    exact (not_le_of_gt hθb) (hReg.symm.trans_le hCard)
  let F (f : X → C) : Σ j : C, X → Set.Iic j :=
    ⟨(bounds f).choose, fun i => ⟨f i,(bounds f).choose_spec i⟩⟩
  have hF : Function.Injective F := by
    intro f g h
    exact funext (fun i => congrArg (fun z : Σ j : C, X → Set.Iic j => (z.2 i).val) h)
  have hFun (j : C) : Cardinal.mk (X → Set.Iic j) ≤ b := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
    exact (Cardinal.power_le_power_right (Order.le_of_lt_succ (initial_segment_lt hb j))).trans hPrev
  refine (?_ : b ^ θ ≤ b).antisymm (lower_power hθ)
  have hs : Cardinal.mk (Σ j : C, X → Set.Iic j) ≤ b := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => b) hFun).trans ?_
    rw [Cardinal.sum_const',Cardinal.mk_ord_toType,Cardinal.mul_eq_self hb]
  have ht := (Cardinal.mk_le_of_injective hF).trans hs
  rwa [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_out] at ht

theorem truncation_power {s q θ : Cardinal.{u}} (hs : ℵ₀ ≤ s)
    (hq : q < s) (hinf : Order.IsSuccLimit s)
    (hBelow : ∀ a, q ≤ a → a < s → a ^ θ ≤ Order.succ a) :
    s ^ θ ≤ s ^ s.ord.cof := by
  let C := OrdCarrier s
  let X := θ.out
  obtain ⟨J,hJ,hJc⟩ := Order.exists_cof_eq C
  have hc : Cardinal.mk J = s.ord.cof := hJc.trans (Ordinal.cof_toType s.ord)
  let F (f : X → C) (j : J) (x : X) : Option (Set.Iic j.val) :=
    if h : f x ≤ j.val then some ⟨f x,h⟩ else none
  have hf : Function.Injective F := by
    intro f g he
    funext x
    obtain ⟨j,hj,h⟩ := hJ (max (f x) (g x))
    have h1 := (le_max_left (f x) (g x)).trans h
    have h2 := (le_max_right (f x) (g x)).trans h
    have hEq := congrFun (congrFun he ⟨j,hj⟩) x
    have hEq' : (⟨f x,h1⟩ : Set.Iic j) = ⟨g x,h2⟩ := by simpa [F,h1,h2] using hEq
    exact congrArg Subtype.val hEq'
  have hI (j : J) : Cardinal.mk (Option (Set.Iic j.val)) < s := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt hs (initial_segment_lt hs j.val) (Cardinal.one_lt_aleph0.trans_le hs)
  have hLayer (j : J) : Cardinal.mk (X → Option (Set.Iic j.val)) ≤ s := by
    let t := max q (Cardinal.mk (Option (Set.Iic j.val)))
    have ht : t < s := max_lt hq (hI j)
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
    exact (Cardinal.power_le_power_right (le_max_right _ _)).trans
      ((hBelow t (le_max_left _ _) ht).trans (hinf.succ_lt ht).le)
  have hCod : Cardinal.mk ((j : J) → X → Option (Set.Iic j.val)) ≤ s ^ s.ord.cof := by
    rw [Cardinal.mk_pi]
    refine (Cardinal.prod_le_prod _ (fun _ => s) hLayer).trans ?_
    rw [Cardinal.prod_const,Cardinal.lift_id,Cardinal.lift_id,hc]
  have h := (Cardinal.mk_le_of_injective hf).trans hCod
  rwa [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_out] at h

theorem cofinality_at_limit {α : Ordinal.{u}} {b : Cardinal.{u}}
    (hb : ℵ₀ < b) (hbα : b < ℵ_ α) (hLim : Order.IsSuccLimit b) :
    b.ord.cof ≤ α.card + ℵ₀ := by
  have he : b ∈ Set.range (⇑Cardinal.aleph : Ordinal.{u} → Cardinal.{u}) :=
    Cardinal.range_aleph.symm ▸ (show b ∈ Set.Ici ℵ₀ from hb.le)
  obtain ⟨β,rfl⟩ := he
  have hβα := Cardinal.aleph_lt_aleph.mp hbα
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with h|⟨γ,rfl⟩|h
  · subst β
    simp at hb
  · have hl := hLim.succ_lt (Cardinal.aleph_lt_aleph.mpr (Order.lt_succ γ))
    rw [Cardinal.succ_aleph,Order.succ_eq_add_one] at hl
    exact (lt_irrefl _ hl).elim
  · rw [Cardinal.ord_aleph,Ordinal.cof_omega h]
    exact (Ordinal.cof_le_card β).trans ((Ordinal.card_le_card hβα.le).trans le_self_add)

def IndexFloor (α : Ordinal.{u}) : Cardinal.{u} := α.card + ℵ₀

theorem floor_infinite (α : Ordinal.{u}) : ℵ₀ ≤ IndexFloor α :=
  le_add_of_nonneg_left zero_le

def TailPowerLaw (κ : Cardinal.{u}) : Prop :=
  ∃ k < κ, ∀ s, k ≤ s → s < κ → s.IsSingular → s ^ s.ord.cof = Order.succ s

/-- The usual SCH hypothesis with its standard 2^cf(s) < s guard, on a tail. -/
def TailSCH (κ : Cardinal.{u}) : Prop :=
  ∃ k < κ, ∀ s, k ≤ s → s < κ → s.IsSingular → 2 ^ s.ord.cof < s →
    s ^ s.ord.cof = Order.succ s

def TailSuccessors (κ θ : Cardinal.{u}) : Prop :=
  ∃ k < κ, ∀ p : Cardinal.{u}, k ≤ Order.succ p → Order.succ p < κ →
    (Order.succ p) ^ θ = Order.succ p

theorem tail_induction (α : Ordinal.{u}) {k q : Cardinal.{u}}
    (hkq : k ≤ q) (hFloor : IndexFloor α < q)
    (hBase : q ^ IndexFloor α = q)
    (hLaw : ∀ s, k ≤ s → s < ℵ_ α → s.IsSingular → s ^ s.ord.cof = Order.succ s) :
    ∀ b, q ≤ b → b < ℵ_ α → b ^ IndexFloor α ≤ Order.succ b ∧
      (¬ Order.IsSuccLimit b → b ^ IndexFloor α = b) := by
  intro b
  refine wellFounded_lt.induction (C := fun b : Cardinal.{u} => q ≤ b → b < ℵ_ α →
    b ^ IndexFloor α ≤ Order.succ b ∧ (¬ Order.IsSuccLimit b → b ^ IndexFloor α = b)) b (fun b ih => ?_)
  intro hqb hb
  rcases hqb.eq_or_lt with h|hqb
  · subst b
    exact ⟨hBase.trans_le (Order.le_succ q),fun _ => hBase⟩
  · have hb_inf := (floor_infinite α).trans (hFloor.trans hqb).le
    by_cases hLim : Order.IsSuccLimit b
    · have hcf : b.ord.cof ≤ IndexFloor α :=
        cofinality_at_limit ((floor_infinite α).trans_lt (hFloor.trans hqb)) hb hLim
      have hS : b.IsSingular :=
        (Cardinal.isSingular_iff b).mpr ⟨hb_inf,(hcf.trans_lt (hFloor.trans hqb)).ne⟩
      have hBound := truncation_power hb_inf hqb hLim
        (fun a haq hab => (ih a hab haq (hab.trans hb)).1)
      exact ⟨hBound.trans_eq (hLaw b (hkq.trans hqb.le) hb hS),fun h => (h hLim).elim⟩
    · have hp : ¬ Order.IsSuccPrelimit b := by
        intro h
        exact hLim ((Cardinal.isSuccLimit_iff).mpr ⟨(Cardinal.aleph0_pos.trans_le hb_inf).ne.symm,h⟩)
      obtain ⟨p,rfl⟩ := Order.not_isSuccPrelimit_iff_mem_range_succ.mp hp
      have hqp : q ≤ p := Order.le_of_lt_succ hqb
      have hlt : p < Order.succ p := Order.lt_succ p
      have hPrev := (ih p hlt hqp (hlt.trans hb)).1
      have he := bounded_succ_power ((floor_infinite α).trans (hFloor.le.trans hqp))
        (floor_infinite α) (hFloor.trans hqb) hPrev
      exact ⟨he.trans_le (Order.le_succ _),fun _ => he⟩

theorem tail_from_power_law (α : Ordinal.{u}) (hSL : (ℵ_ α).IsStrongLimit)
    (hFloor : IndexFloor α < ℵ_ α) (hLaw : TailPowerLaw (ℵ_ α)) :
    TailSuccessors (ℵ_ α) (IndexFloor α) := by
  obtain ⟨k,hk,h⟩ := hLaw
  let η := max k (IndexFloor α)
  let q := (2 : Cardinal.{u}) ^ η
  have hη := max_lt hk hFloor
  have hq := hSL.isStrongPrelimit hη
  have hηq : η < q := Cardinal.cantor η
  have hθ : IndexFloor α ≤ η := le_max_right _ _
  have hBase : q ^ IndexFloor α = q := by
    change ((2 : Cardinal.{u}) ^ η) ^ IndexFloor α = 2 ^ η
    rw [← Cardinal.power_mul,Cardinal.mul_eq_max ((floor_infinite α).trans hθ) (floor_infinite α),
      max_eq_left hθ]
  refine ⟨q,hq,fun p hp hb => ?_⟩
  refine (tail_induction α ((le_max_left _ _).trans hηq.le)
    (hθ.trans_lt hηq) hBase h _ hp hb).2 ?_
  intro h
  exact (lt_irrefl _) (h.succ_lt (Order.lt_succ p))

theorem tail_power_law_of_SCH (α : Ordinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hSL : (ℵ_ α).IsStrongLimit) (hFloor : IndexFloor α < ℵ_ α)
    (hSCH : TailSCH (ℵ_ α)) : TailPowerLaw (ℵ_ α) := by
  obtain ⟨k,hk,h⟩ := hSCH
  let m := max k (2 ^ IndexFloor α)
  have hm : m < ℵ_ α := max_lt hk (hSL.isStrongPrelimit hFloor)
  refine ⟨Order.succ m,hκ.isSuccLimit.succ_lt hm,fun s hms hs hS => ?_⟩
  have h2θ : (2 : Cardinal.{u}) ^ IndexFloor α < s :=
    (le_max_right _ _).trans_lt ((Order.lt_succ m).trans_le hms)
  have hsInf : ℵ₀ < s := ((floor_infinite α).trans_lt (Cardinal.cantor (IndexFloor α))).trans h2θ
  have hcf := cofinality_at_limit hsInf hs hS.isSuccLimit
  exact h s ((le_max_left _ _).trans ((Order.le_succ m).trans hms)) hs hS
    ((Cardinal.power_le_power_left two_ne_zero hcf).trans_lt h2θ)

/-- Corollary 17.3.5, uni:val:sch, including the literal eventual-SCH
variant with its usual strong-power guard. The exponent is exactly
the printed |alpha| + aleph-zero. -/
theorem uni_val_sch (α : Ordinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hSL : (ℵ_ α).IsStrongLimit) (hFloor : IndexFloor α < ℵ_ α) :
    (TailPowerLaw (ℵ_ α) → TailSuccessors (ℵ_ α) (IndexFloor α)) ∧
    (TailSCH (ℵ_ α) → TailSuccessors (ℵ_ α) (IndexFloor α)) :=
  ⟨tail_from_power_law α hSL hFloor,
    fun h => tail_from_power_law α hSL hFloor (tail_power_law_of_SCH α hκ hSL hFloor h)⟩

#print axioms bounded_succ_power
#print axioms truncation_power
#print axioms cofinality_at_limit
#print axioms tail_induction
#print axioms uni_val_sch
end
end IU.Root.EventualSCH
