import RawFamily
import RawEnumeration

/-! §16.3.1. Forced ordinal equality, including names only typed locally.
The same checked ordinal roster is used before and after extension. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1631
open Cardinal IU1632 EastonBV EastonBV.Name
universe u

variable {B K : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

theorem partition_ext {a b : Index B K} (h : ∀ i, a.piece i = b.piece i) : a = b := by
  cases a
  cases b
  have e := funext h
  dsimp only at e
  cases e
  rfl

/-- An enlargement of every cell of a partition that remains a partition
must be exact. -/
theorem partition_rigid {a b : Index B K} (h : ∀ i, a.piece i ≤ b.piece i) : a = b := by
  apply partition_ext
  intro i
  apply le_antisymm (h i)
  have cut : b.piece i = ⨆ j, b.piece i ⊓ a.piece j := by
    rw [← inf_iSup_eq, a.total, inf_top_eq]
  rw [cut]
  refine iSup_le fun j => ?_
  rcases eq_or_ne i j with rfl | ne
  · exact inf_le_right
  · exact (inf_le_inf_left _ (h j)).trans ((b.apart ne).le_bot.trans bot_le)

theorem agree_eq_top_iff (a b : Index B K) : a.agree b = ⊤ ↔ a = b := by
  constructor
  · intro e
    apply partition_rigid
    intro i
    have h : a.piece i = a.piece i ⊓ a.agree b := by rw [e, inf_top_eq]
    rw [h, Index.agree, inf_iSup_eq]
    refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | ne
    · exact inf_le_right.trans inf_le_right
    · exact (inf_le_inf_left _ inf_le_left).trans ((a.apart ne).le_bot.trans bot_le)
  · rintro rfl
    exact a.agree_self

/-- A well-founded name obtained by mixing the entire ordinal roster. -/
def denote (a : Index B κ.ord.ToType) : Name B :=
  mix a.piece (fun i => check (ordLabel κ.ord i))

private theorem denote_le (a : Index B κ.ord.ToType) (i : κ.ord.ToType) :
    a.piece i ≤ beq (denote a) (check (ordLabel κ.ord i)) :=
  mix_at a.piece (fun j => check (ordLabel κ.ord j)) (fun _ _ ne => a.apart ne) i

theorem denote_mem (a : Index B κ.ord.ToType) :
    mem (denote a) (check (ordPreset κ.ord)) = ⊤ := by
  rw [checkedRoster_mem]
  exact top_unique (a.total.ge.trans (iSup_mono (denote_le a)))

abbrev ColorName (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :=
  {x : Name B // mem x (check (ordPreset κ.ord)) = ⊤}

/-- Read the complete family of Boolean equality values. -/
def colors (x : ColorName B κ) : Index B κ.ord.ToType where
  piece i := beq x.val (check (ordLabel κ.ord i))
  total := (checkedRoster_mem κ.ord x.val).symm.trans x.property
  apart := by
    classical
    intro i j ne
    apply disjoint_iff_inf_le.mpr
    rw [beq_symm x.val (check (ordLabel κ.ord i))]
    exact (beq_trans _ _ _).trans_eq (by
      rw [check_beq, ite_eq_right (fun h => ne (ordLabel_inj _ _ _ h))])

theorem colors_denote (a : Index B κ.ord.ToType) :
    colors (κ := κ) ⟨denote a, denote_mem a⟩ = a :=
  (partition_rigid (a := a) (b := colors (κ := κ) ⟨denote a, denote_mem a⟩)
    (denote_le a)).symm

theorem denote_at (a : Index B κ.ord.ToType) (i : κ.ord.ToType) :
    beq (denote a) (check (ordLabel κ.ord i)) = a.piece i :=
  congrArg (fun b : Index B κ.ord.ToType => b.piece i) (colors_denote a)

theorem colors_spec (x : ColorName B κ) : beq x.val (denote (colors x)) = ⊤ := by
  apply top_unique
  refine (colors x).total.ge.trans (iSup_le fun i => ?_)
  have h := (denote_le (colors x) i).trans_eq (beq_symm _ _)
  exact (le_inf le_rfl h).trans (beq_trans _ _ _)

/-- Agreement computes the full truth value of equality, also on every
proper Boolean condition. -/
theorem denote_agree (a b : Index B κ.ord.ToType) :
    beq (denote a) (denote b) = a.agree b := by
  apply le_antisymm
  · calc
      _ = ⨆ i, a.piece i ⊓ beq (denote a) (denote b) := by
        rw [← iSup_inf_eq, a.total, top_inf_eq]
      _ ≤ _ := by
        refine iSup_mono fun i => le_inf inf_le_left ?_
        rw [← denote_at b i, beq_symm (denote b)]
        exact (inf_le_inf_right _ ((denote_le a i).trans_eq (beq_symm _ _))).trans
          (beq_trans _ _ _)
  · exact iSup_le fun i =>
      (inf_le_inf (denote_le a i) ((denote_le b i).trans_eq (beq_symm _ _))).trans
        (beq_trans _ _ _)

def forcedColorEq (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :
    Setoid (ColorName B κ) where
  r x y := beq x.val y.val = ⊤
  iseqv := {
    refl := fun x => beq_refl x.val
    symm := fun {x y} h => (beq_symm y.val x.val).trans h
    trans := fun {x y z} h k => top_unique
      ((le_inf h.ge k.ge).trans (beq_trans x.val y.val z.val))
  }

/-- Quotient of all ordinal names by forced equality. -/
def partitionEquiv (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :
    Quotient (forcedColorEq B κ) ≃ Index B κ.ord.ToType where
  toFun := Quotient.lift colors (by
    intro x y h
    change beq x.val y.val = ⊤ at h
    apply partition_rigid
    intro i
    exact (le_inf (le_top.trans (h.ge.trans_eq (beq_symm _ _))) le_rfl).trans
      (beq_trans y.val x.val (check (ordLabel κ.ord i))))
  invFun a := Quotient.mk _ ⟨denote a, denote_mem a⟩
  left_inv := by
    intro z
    refine Quotient.inductionOn z fun x => Quotient.sound ?_
    exact (beq_symm (denote (colors x)) x.val).trans (colors_spec x)
  right_inv := colors_denote

def pureColor (B : Type u) [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
    (i : κ.ord.ToType) : Index B κ.ord.ToType :=
  colors (κ := κ) ⟨check (ordLabel κ.ord i), checkedRoster_mem_at κ.ord i⟩

theorem pureColor_at (B : Type u) [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
    (i : κ.ord.ToType) : (pureColor B i).piece i = ⊤ :=
  beq_refl _

theorem pureColor_injective (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B]
    (κ : Cardinal.{u}) : Function.Injective (pureColor B (κ := κ)) := by
  intro i j e
  by_contra ne
  have h := ((pureColor B i).apart ne).le_bot
  rw [pureColor_at, e, pureColor_at, top_inf_eq] at h
  exact top_ne_bot (bot_unique h)

/-- Fill the unused part of a partially typed name with the specified
checked ordinal. The same Boolean condition is retained throughout. -/
private theorem fill (d : κ.ord.ToType) (p : B) (x : Name B)
    (hx : p ≤ mem x (check (ordPreset κ.ord))) :
    ∃ y : ColorName B κ, p ≤ beq x y.val ∧
      pᶜ ≤ beq y.val (check (ordLabel κ.ord d)) := by
  let w (i : ULift.{u} Bool) : B := if i.down then p else pᶜ
  let z (i : ULift.{u} Bool) : Name B := if i.down then x else check (ordLabel κ.ord d)
  let y := mix w z
  have sep (i j : ULift.{u} Bool) (h : i ≠ j) : Disjoint (w i) (w j) := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  have he : p ≤ beq x y := (mix_at w z sep ⟨true⟩).trans_eq (beq_symm _ _)
  have hd : pᶜ ≤ beq y (check (ordLabel κ.ord d)) := mix_at w z sep ⟨false⟩
  refine ⟨⟨y, top_unique ?_⟩, he, hd⟩
  rw [← sup_compl_eq_top (x := p)]
  exact sup_le ((le_inf he hx).trans (mem_congr_item _ _ _))
    ((le_inf (hd.trans_eq (beq_symm _ _)) (le_top.trans
      (checkedRoster_mem_at (B := B) κ.ord d).ge)).trans (mem_congr_item _ _ _))

def complete (d : κ.ord.ToType) (p : B) (x : Name B)
    (hx : p ≤ mem x (check (ordPreset κ.ord))) : Index B κ.ord.ToType :=
  colors (fill d p x hx).choose

theorem complete_at (d : κ.ord.ToType) (p : B) (x : Name B)
    (hx : p ≤ mem x (check (ordPreset κ.ord))) :
    p ≤ beq x (denote (complete d p x hx)) :=
  (le_inf (fill d p x hx).choose_spec.1
    (le_top.trans (colors_spec (fill d p x hx).choose).ge)).trans (beq_trans _ _ _)

theorem complete_off (d : κ.ord.ToType) (p : B) (x : Name B)
    (hx : p ≤ mem x (check (ordPreset κ.ord))) :
    pᶜ ≤ (complete d p x hx).piece d :=
  (fill d p x hx).choose_spec.2

end IU1631
end

#print axioms IU1631.partitionEquiv
#print axioms IU1631.denote_agree
#print axioms IU1631.complete_at
#print axioms IU1631.complete_off
