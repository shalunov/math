module

public import ExactFixedTupleBudget

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

def ladderCard (θ : Cardinal.{u}) (n : ℕ) : Cardinal.{u} := Order.succ^[n] θ

theorem ladderCard_strictMono (θ : Cardinal.{u}) : StrictMono (ladderCard θ) :=
  strictMono_nat_of_lt_succ fun n => by
    change Order.succ^[n] θ < Order.succ^[n.succ] θ
    rw [Function.iterate_succ_apply']
    exact Order.lt_succ _

theorem ladderCard_surj_interval (θ κ d : Cardinal.{u})
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hθd : θ ≤ d) (hdκ : d < κ) :
    ∃ n, ladderCard θ n = d := by
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (hdκ.trans_le hSup.ge)
  have H (n : ℕ) : d ≤ ladderCard θ n → ∃ j, ladderCard θ j = d := by
    induction n with
    | zero => exact fun h => ⟨0,le_antisymm hθd h⟩
    | succ n ih =>
      intro h
      rcases lt_or_eq_of_le h with h | h
      · apply ih
        apply Order.le_of_lt_succ
        exact h.trans_le (Function.iterate_succ_apply' Order.succ n θ).le
      · exact ⟨n+1,h.symm⟩
  exact H i.down hi.le

def ladderIndex (θ κ d : Cardinal.{u})
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hθd : θ ≤ d) (hdκ : d < κ) : ℕ :=
  (ladderCard_surj_interval θ κ d hSup hθd hdκ).choose

theorem ladderIndex_spec (θ κ d : Cardinal.{u})
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hθd : θ ≤ d) (hdκ : d < κ) :
    ladderCard θ (ladderIndex θ κ d hSup hθd hdκ) = d :=
  (ladderCard_surj_interval θ κ d hSup hθd hdκ).choose_spec

theorem ladderIndex_mono {θ κ d e : Cardinal.{u}}
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hd : θ ≤ d) (he : θ ≤ e) (hdκ : d < κ) (heκ : e < κ) (h : d ≤ e) :
    ladderIndex θ κ d hSup hd hdκ ≤ ladderIndex θ κ e hSup he heκ := by
  apply (ladderCard_strictMono θ).le_iff_le.mp
  rw [ladderIndex_spec,ladderIndex_spec]
  exact h

/-- A set of entries b above θ and bounded by one d<κ has finite, not
merely countable, size when b is injective. -/
theorem finite_entries_below_of_ladder {J : Type u} {θ κ d : Cardinal.{u}}
    (b : J → Cardinal.{u}) (hbI : Function.Injective b)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hθ : ∀ j, θ ≤ b j) (hbd : ∀ j, b j ≤ d) (hθd : θ ≤ d) (hd : d < κ) :
    Cardinal.mk J < ℵ₀ := by
  let n := ladderIndex θ κ d hSup hθd hd
  let f (j : J) : ULift.{u} (Fin (n+1)) :=
    ⟨⟨ladderIndex θ κ (b j) hSup (hθ j) ((hbd j).trans_lt hd),
      Nat.lt_succ_iff.mpr (ladderIndex_mono hSup (hθ j) hθd ((hbd j).trans_lt hd) hd (hbd j))⟩⟩
  have hf : Function.Injective f := by
    intro a c h
    apply hbI
    have h0 := congrArg (fun n : ULift.{u} (Fin (n+1)) => ladderCard θ n.down.val) h
    change ladderCard θ (ladderIndex θ κ (b a) hSup (hθ a) ((hbd a).trans_lt hd)) =
      ladderCard θ (ladderIndex θ κ (b c) hSup (hθ c) ((hbd c).trans_lt hd)) at h0
    rwa [ladderIndex_spec,ladderIndex_spec] at h0
  have hF : Cardinal.mk (ULift.{u} (Fin (n+1))) = (↑(n+1) : Cardinal.{u}) := by simp
  exact ((Cardinal.mk_le_of_injective hf).trans_eq hF).trans_lt Cardinal.natCast_lt_aleph0

theorem mk_ladder_entry_le_aleph0 {θ κ k : Cardinal.{u}}
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) (hθk : θ ≤ k) :
    Cardinal.mk (SuccessorEntry κ k) ≤ ℵ₀ := by
  let f (j : SuccessorEntry κ k) : ULift.{u} ℕ :=
    ULift.up (ladderIndex θ κ (entryScale j) hSup (hθk.trans j.property.1) j.val.value_lt)
  have hf : Function.Injective f := by
    intro a c h
    apply entryScale_injective
    have h0 := congrArg (fun j : ULift.{u} ℕ => ladderCard θ j.down) h
    change ladderCard θ (ladderIndex θ κ (entryScale a) hSup (hθk.trans a.property.1) a.val.value_lt) =
      ladderCard θ (ladderIndex θ κ (entryScale c) hSup (hθk.trans c.property.1) c.val.value_lt) at h0
    exact (ladderIndex_spec θ κ (entryScale a) hSup (hθk.trans a.property.1) a.val.value_lt).symm.trans
      (h0.trans (ladderIndex_spec θ κ (entryScale c) hSup (hθk.trans c.property.1) c.val.value_lt))
  exact (Cardinal.mk_le_of_injective hf).trans_eq (by simp)

theorem successor_tail_iSup {κ k : Cardinal.{u}} (hκ : κ.IsSingular) (hk : k < κ) :
    (⨆ i : SuccessorEntry κ k, entryScale i) = κ := by
  apply le_antisymm (ciSup_le' fun i => i.val.value_lt.le)
  by_contra! h
  let d := max k (⨆ i : SuccessorEntry κ k, entryScale i)
  have hd : d < κ := max_lt hk h
  have hs : Order.succ d < κ := hκ.isSuccLimit.succ_lt hd
  have hmem : Order.succ d ∈ Set.range (entryScale (κ := κ) (k := k)) := by
    rw [entryScale_range]
    exact ⟨(le_max_left _ _).trans (Order.le_succ d),hs,⟨d,rfl⟩⟩
  obtain ⟨j,hj⟩ := hmem
  have hj' : Order.succ d ≤ ⨆ i : SuccessorEntry κ k, entryScale i :=
    hj.symm.trans_le (le_ciSup Cardinal.bddAbove_of_small j)
  exact (Order.lt_succ d).not_ge (hj'.trans (le_max_right _ _))

/-- Uniform finite products of b-sized sets cost b, with no assumption b^θ=b. -/
theorem mk_pi_le_finite_budget {J : Type u} {Y : J → Type u} {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hJ : Cardinal.mk J < ℵ₀) (hY : ∀ i, Cardinal.mk (Y i) ≤ b) :
    Cardinal.mk (∀ i, Y i) ≤ b := by
  have h : Cardinal.mk (∀ i, Y i) ≤ b ^ Cardinal.mk J := by
    rw [Cardinal.mk_pi,← Cardinal.prod_const']
    exact Cardinal.prod_le_prod _ _ hY
  exact h.trans (Cardinal.pow_le hb hJ)

variable {θ κ k : Cardinal.{u}}
variable (P : AddressPools (entryScale (κ := κ) (k := k)))

/-- The literal finite address field count, valid even when 2^θ>κ. -/
theorem mk_vertexName_le_finite_ladder (c : SuccessorEntry κ k)
    (hθ : ℵ₀ ≤ θ) (hθk : θ ≤ k)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (hD : Cardinal.mk (DegreeCode κ) ≤ θ)
    (hPast : ∀ a h, Cardinal.mk (P.Choice a c h) ≤ entryScale c) :
    Cardinal.mk (VertexName P κ c) ≤ entryScale c := by
  let I := SuccessorEntry κ k
  let b := entryScale (κ := κ) (k := k)
  let I₀ := {a : I // b a < b c}
  let Past := ∀ a : I₀, P.Choice a.val c a.property
  let I₁ (d : DegreeCode κ) := {t : I // b c < b t ∧ b t ≤ d.value}
  let Future (d : DegreeCode κ) := I₁ d → (b c).ord.ToType
  let f (x : VertexName P κ c) : (b c).ord.ToType × (Σ d : DegreeCode κ, Past × Future d) :=
    (x.localIndex,⟨x.label,(fun a => x.past a.val a.property),
      (fun t => x.future t.val t.property.1 t.property.2)⟩)
  have hf : Function.Injective f := by
    intro x y h
    rcases x with ⟨xl,xd,xp,xf⟩
    rcases y with ⟨yl,yd,yp,yf⟩
    have hl : xl = yl := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hd : xd = yd := congrArg Sigma.fst h₂
    subst yl
    subst yd
    have hh := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    have hP : xp = yp := by
      funext a ha
      exact congrFun (congrArg Prod.fst hh) ⟨a,ha⟩
    have hF : xf = yf := by
      funext a ha hd
      exact congrFun (congrArg Prod.snd hh) ⟨a,ha,hd⟩
    subst yp
    subst yf
    rfl
  have hθb (j : I) : θ ≤ b j := hθk.trans j.property.1
  have hbω := hθ.trans (hθb c)
  have hI₀ : Cardinal.mk I₀ < ℵ₀ :=
    finite_entries_below_of_ladder (fun j : I₀ => b j.val)
      (fun _ _ h => Subtype.ext (entryScale_injective h)) hSup
      (fun j => hθb j.val) (fun j => j.property.le) (hθb c) c.val.value_lt
  have hP : Cardinal.mk Past ≤ b c :=
    mk_pi_le_finite_budget hbω hI₀ (fun j => hPast j.val j.property)
  have hF (d : DegreeCode κ) : Cardinal.mk (Future d) ≤ b c := by
    by_cases hd : θ ≤ d.value
    · have hf : Cardinal.mk (I₁ d) < ℵ₀ :=
        finite_entries_below_of_ladder (fun j : I₁ d => b j.val)
          (fun _ _ h => Subtype.ext (entryScale_injective h)) hSup
          (fun j => hθb j.val) (fun j => j.property.2) hd d.value_lt
      exact mk_pi_le_finite_budget hbω hf (fun _ => (Cardinal.mk_ord_toType _).le)
    · let _ : IsEmpty (I₁ d) := ⟨fun j => hd ((hθb j.val).trans j.property.2)⟩
      exact mk_pi_le_finite_budget hbω (by rw [Cardinal.mk_eq_zero]; exact Cardinal.aleph0_pos) (fun _ => (Cardinal.mk_ord_toType _).le)
  have hD' : Cardinal.mk (Σ d : DegreeCode κ, Past × Future d) ≤ b c := by
    rw [Cardinal.mk_sigma]
    apply ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' (hD.trans (hθb c))
      (ciSup_le' fun d => ?_))).trans_eq (Cardinal.mul_eq_self hbω)
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hP (hF d)).trans_eq (Cardinal.mul_eq_self hbω)
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (mul_le_mul' le_rfl hD').trans_eq (Cardinal.mul_eq_self hbω)

def finiteLadderAddressPools (hθ : ℵ₀ ≤ θ) (hθk : θ ≤ k)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    {P : AddressPools (entryScale (κ := κ) (k := k)) // ∀ a c h,
      Cardinal.mk (P.Choice a c h) ≤ entryScale c} := by
  refine addressPoolsOfSmallCovers entryScale entryScale
    (fun a => hθ.trans (hθk.trans a.property.1)) (fun a c _ => ?_)
  obtain ⟨n,hn⟩ := ladderCard_surj_interval θ κ (entryScale c) hSup
    (hθk.trans c.property.1) c.val.value_lt
  rw [← hn]
  exact small_covers_finite_successor θ hθ n (entryScale a) (hθk.trans a.property.1)
    _ (Cardinal.mk_ord_toType (ladderCard θ n))

end
#print axioms mk_vertexName_le_finite_ladder
#print axioms mk_ladder_entry_le_aleph0
#print axioms finiteLadderAddressPools
end IU.ValencyUpper

