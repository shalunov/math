import CHRows

/-! The product and birth definitions on the rows of the new program. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem prefix_iff {t : ℕ} (h : t ≤ B.F.r) (j k : B.Out) :
    (∀ p, trim (h.trans (Nat.le_succ _)) (B.F.oldCode (B.emit j p)) =
      trim (h.trans (Nat.le_succ _)) (B.F.oldCode (B.emit k p))) ↔
    trim ((h.trans (Nat.le_succ _)).trans B.F.grid.wide) j =
      trim ((h.trans (Nat.le_succ _)).trans B.F.grid.wide) k := by
  constructor
  · intro he
    funext i
    let i' : B.Ix := i.castLE (h.trans (Nat.le_succ _))
    have hi : i'.val < B.F.r := i.isLt.trans_le h
    have hp := (B.digit_iff j k B.beginCell i').mp (by
      intro z
      have hp := he (finProdFinEquiv (B.beginCell,z))
      rw [B.at_cell,B.at_cell,atom,atom,apply_symm_apply,apply_symm_apply] at hp
      exact congrFun hp i)
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi] at hp
    exact hp
  · intro he p
    obtain ⟨⟨c,z⟩,rfl⟩ := finProdFinEquiv.surjective p
    rw [B.at_cell,B.at_cell,atom,atom,apply_symm_apply,apply_symm_apply]
    funext i
    let i' : B.Ix := i.castLE (h.trans (Nat.le_succ _))
    have hi : i'.val < B.F.r := i.isLt.trans_le h
    refine (B.digit_iff j k c i').mpr ?_ z
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi]
    exact congrFun he i

theorem central_emit (j k : B.Out) :
    (∀ z : B.Col, Window.central B.F.grid.p B.F.grid.J B.k z.val →
      B.emit j z = B.emit k z) ↔ trim B.F.grid.wide j = trim B.F.grid.wide k := by
  rw [← B.physical_center]
  constructor
  · intro he p hp
    rw [B.ordered,B.ordered]
    exact he _ hp
  · intro he z hz
    obtain ⟨p,rfl⟩ := (finCongr B.columns).surjective z
    rw [← B.ordered,← B.ordered]
    exact he p hz

end Bank

variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem product_rule (h : t ≤ Variable.rank T n) (j k : Row T (n+1)) :
    π T (h.trans (inc T n)) j = π T (h.trans (inc T n)) k ↔
      ∀ z, π T h (input T e n j z) = π T h (input T e n k z) := by
  rw [← (expose T (h.trans (inc T n))).injective.eq_iff,expose_row,expose_row]
  simp only [← (expose T h).injective.eq_iff,expose_row,input_code]
  exact ((bank T e n).prefix_iff h (code T (n+1) j) (code T (n+1) k)).symm

theorem birth_rule (h : Variable.rank T n+1 ≤ Variable.rank T (n+1)) (j k : Row T (n+1)) :
    π T h j = π T h k ↔
    ∀ z : Slot T e n, Window.central (Scale.p (n+1)) (bank T e n).F.grid.J
      (bank T e n).k z.val → input T e n j z = input T e n k z := by
  rw [← (expose T h).injective.eq_iff,expose_row,expose_row]
  simp only [input,(backRow T e n).injective.eq_iff]
  exact ((bank T e n).central_emit (code T (n+1) j) (code T (n+1) k)).symm

end ToralAbC.Nested.Channel
