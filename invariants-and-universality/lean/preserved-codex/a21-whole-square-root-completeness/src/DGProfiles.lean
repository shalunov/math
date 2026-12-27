import DGBounded

/-! A complete cell reads the same prefix relation after either
triangular chart. Both implications are pointwise on actual columns. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable {t : ℕ}

theorem cell_prefix (ht : t ≤ B.F.r) (j k : B.Out) (c : B.Cell) :
    (∀ z : B.Time,
      trim (ht.trans (Nat.le_succ _)) (B.F.oldCode (stream T B j (finProdFinEquiv (c,z)))) =
      trim (ht.trans (Nat.le_succ _)) (B.F.oldCode (stream T B k (finProdFinEquiv (c,z))))) ↔
    trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j =
      trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k := by
  rw [← (atMode T (switch B c) n t).injective.eq_iff,← use_prefix T B ht,← use_prefix T B ht]
  simp only [at_cell,Bank.atom,apply_symm_apply]
  let x := useChart T B (switch B c) j
  let y := useChart T B (switch B c) k
  constructor
  · intro h
    funext i
    let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
    have hr : r.val < B.F.r := i.isLt.trans_le ht
    have eq := (B.digit_iff x y c r).mp (fun z => congrFun (h z) i)
    rw [B.selected_inherited _ _ _ hr,B.selected_inherited _ _ _ hr] at eq
    exact eq
  · intro h z
    funext i
    let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
    have hr : r.val < B.F.r := i.isLt.trans_le ht
    refine (B.digit_iff x y c r).mpr ?_ z
    rw [B.selected_inherited _ _ _ hr,B.selected_inherited _ _ _ hr]
    exact congrFun h i

theorem cell_iff (j k : B.Out) (c : B.Cell) :
    (∀ z : B.Time, stream T B j (finProdFinEquiv (c,z)) =
      stream T B k (finProdFinEquiv (c,z))) ↔
      ∀ z : B.Time, B.atom j c z = B.atom k c z := by
  simp only [at_cell]
  let x := useChart T B (switch B c) j
  let y := useChart T B (switch B c) k
  have hh : (∀ z, trim (Nat.le_succ B.F.r) (B.F.oldCode (B.atom x c z)) =
      trim (Nat.le_succ B.F.r) (B.F.oldCode (B.atom y c z))) ↔
      trim ((Nat.le_succ B.F.r).trans B.F.grid.wide) j =
      trim ((Nat.le_succ B.F.r).trans B.F.grid.wide) k := by
    simpa only [at_cell] using cell_prefix T B (le_refl B.F.r) j k c
  constructor
  · intro h
    have hv := hh.mp (fun z => congrArg (fun u => trim (Nat.le_succ B.F.r) (B.F.oldCode u)) (h z))
    apply (B.atom_iff j k c).mpr
    intro i
    rcases eq_or_lt_of_le (Fin.le_last i) with hi|hi
    · subst i
      have hm := (B.atom_iff x y c).mp h B.lastIx
      unfold x y at hm
      rw [terminal_select,terminal_select] at hm
      exact hm
    · rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi]
      exact congrFun hv ⟨i.val,hi⟩
  · intro h
    have hx : trim ((Nat.le_succ B.F.r).trans B.F.grid.wide) j =
        trim ((Nat.le_succ B.F.r).trans B.F.grid.wide) k := by
      funext i
      let r : B.Ix := i.castLE (Nat.le_succ B.F.r)
      have hr : r.val < B.F.r := i.isLt
      have he := (B.atom_iff j k c).mp h r
      rw [B.selected_inherited _ _ _ hr,B.selected_inherited _ _ _ hr] at he
      exact he
    apply (B.atom_iff x y c).mpr
    intro i
    rcases eq_or_lt_of_le (Fin.le_last i) with hi|hi
    · subst i
      exact (terminal_select T B j c _).trans (((B.atom_iff j k c).mp h B.lastIx).trans
        (terminal_select T B k c _).symm)
    · apply (B.digit_iff x y c i).mp
      intro z
      have he := congrFun (hh.mpr hx z) (⟨i.val,hi⟩ : Fin B.F.r)
      simp only [Bank.atom,apply_symm_apply] at he
      exact he

end ToralAbC.Nested.DualGauge
