import IU1637Cohen
import ExactTransfer1631

/-! §16.3.4, lines 3293–3312. The last Cohen forcing, on the public
carrier of finite partial assignments on κ × ω. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634

open Cardinal EastonGround IU1631 IU1637Cohen
universe u

abbrev Add (κ : Cardinal.{u}) := AddPoset ℵ₀ κ

instance (κ : Cardinal.{u}) : Nonempty (Add κ) := ⟨blank le_rfl⟩

theorem add_ccc (κ : Cardinal.{u}) :
    DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible (Add κ) _) :=
  chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le

theorem add_ro_ccc (κ : Cardinal.{u}) : CCC (PosetRO (Add κ)) :=
  fun A hA => le_aleph0_iff_set_countable.1
    (Order.lt_succ_iff.1 (ro_cc (add_ccc κ) A hA.1 hA.2))

variable {κ : Cardinal.{u}}

/-- Functionality identifies each graph with its finite domain. -/
theorem add_size (hκ : ℵ₀ ≤ κ) : #(Add κ) = κ := by
  let X := Color κ × Color (ℵ₀ : Cardinal.{u})
  have hX : #X = κ := by
    simp only [X, Color, mk_prod, lift_id, mk_ord_toType]
    exact mul_eq_left hκ hκ aleph0_pos.ne'
  have hY : #(X × Bool) ≤ κ := by
    rw [mk_prod, lift_uzero, hX, mk_bool, lift_ofNat]
    exact (mul_le_max _ _).trans (max_le (max_le le_rfl (ofNat_lt_aleph0.le.trans hκ)) hκ)
  have small (p : Add κ) : #p.graph < ℵ₀ := by
    have hi : Set.InjOn Prod.fst p.graph := by
      rintro ⟨x,b⟩ hb ⟨y,c⟩ hc (e : x = y)
      subst y
      exact Prod.ext rfl (p.functional hb hc)
    rw [← mk_image_eq_of_injOn _ _ hi]
    exact p.small
  let code (p : Add κ) : {s : Set (X × Bool) // #s < ℵ₀} := ⟨p.graph,small p⟩
  have hi : Function.Injective code := fun _ _ e => graph_ext (congrArg Subtype.val e)
  refine le_antisymm ((mk_le_of_injective hi).trans
    (DeltaCount.small_subsets_card_le hκ hκ hY (powerlt_aleph0 hκ).le)) ?_
  let p : Add κ := blank le_rfl
  have fresh (x : X) : x ∉ dom p := by simp [dom,p,blank]
  let f (x : X) := put le_rfl p x (fresh x) true
  have hf : Function.Injective f := by
    intro x y e
    have hx : (x,true) ∈ (f x).graph := put_bit _ _ _ _ _
    rw [e] at hx
    simpa [f,put,p,blank] using hx
  exact hX.ge.trans (mk_le_of_injective hf)

theorem add_dense (hκ : ℵ₀ ≤ κ) :
    ∃ D : Set (Add κ), #D ≤ κ ∧ SparseNames.DenseBelow (fun p => p ∈ D) :=
  ⟨Set.univ, mk_univ.trans_le (add_size hκ).le, fun p => ⟨p,le_rfl,Set.mem_univ _⟩⟩

/-- The actual preorder clause of §16.3.1. -/
theorem add_transfer (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : Result (PosetRO (Add κ)) κ :=
  (exactTransfer κ hκ).2 (Add κ) (add_ccc κ) (add_dense hκ) hp

/-- Fresh coordinates in two different columns give a stronger condition
assigning the two opposite bits. Hence equality of the two real names
has Boolean value zero. -/
theorem add_distinct (i j : Color κ) (hij : i ≠ j) :
    (⨅ n : Color (ℵ₀ : Cardinal.{u}), (bit ℵ₀ (i,n) ⇨ bit ℵ₀ (j,n)) ⊓
      (bit ℵ₀ (j,n) ⇨ bit ℵ₀ (i,n))) = ⊥ := by
  apply bot_unique
  intro p hp
  have h : condition p ≤ ⨅ n : Color (ℵ₀ : Cardinal.{u}), (bit ℵ₀ (i,n) ⇨ bit ℵ₀ (j,n)) ⊓
      (bit ℵ₀ (j,n) ⇨ bit ℵ₀ (i,n)) := (condition_le_iff _ _).2 hp
  have hf : ∃ n : Color (ℵ₀ : Cardinal.{u}), n ∉ Prod.snd '' dom p := by
    by_contra! hn
    have hs : (Set.univ : Set (Color (ℵ₀ : Cardinal.{u}))) ⊆ Prod.snd '' dom p := fun n _ => hn n
    have hh := (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt p.small)
    rw [mk_univ, show #(Color (ℵ₀ : Cardinal.{u})) = ℵ₀ from mk_ord_toType _] at hh
    exact (lt_irrefl _) hh
  obtain ⟨n, hn⟩ := hf
  have hi : (i,n) ∉ dom p := fun e => hn ⟨_,e,rfl⟩
  let q := put le_rfl p (i,n) hi true
  have hj : (j,n) ∉ dom q := by
    intro hj
    obtain ⟨b,hb⟩ := mem_dom.mp hj
    rcases Set.mem_insert_iff.mp hb with he | he
    · exact hij (Prod.mk.inj (Prod.mk.inj he).1).1.symm
    · exact hn ⟨_,mem_dom.mpr ⟨b,he⟩,rfl⟩
  let r := put le_rfl q (j,n) hj false
  have hrq : r ≤ q := put_le _ _ _ _ _
  have hri : condition r ≤ bit ℵ₀ (i,n) :=
    (condition_mono hrq).trans (bit_true (put_bit le_rfl p (i,n) hi true))
  have hrj : condition r ≤ (bit ℵ₀ (j,n))ᶜ := bit_false (put_bit _ _ _ _ _)
  have hrp : condition r ≤ condition p := condition_mono (hrq.trans (put_le _ _ _ _ _))
  have hbot : condition r ≤ ⊥ :=
    (le_inf ((le_inf hrp hri).trans
      (le_himp_iff.mp ((h.trans (iInf_le _ n)).trans inf_le_left))) hrj).trans inf_compl_eq_bot.le
  exact (roSet_bot r ((condition_le_iff _ _).1 hbot)).elim

end IU1634
end
