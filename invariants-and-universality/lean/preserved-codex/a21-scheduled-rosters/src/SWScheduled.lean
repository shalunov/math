import SWPositions

/-! Finite scheduled-stage endpoints, with the actual Bits input and permutation. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

theorem aligned_words :
    S.words.c.val = S.J₀.val * (2*S.p^2*S.L.val*s.val^2) ∧
    s.val^2 ∣ S.words.c.val ∧ 2*S.J*S.p^2 ∣ Twist.blocks n a.q * S.words.c.val ∧
    S.old.Counts ∧ S.nextRows.Counts ∧
    ∀ w : Word Bits (n+1),
      Balanced (k := S.k) (s := s.val) (d := S.ratio.val) (S.words.letters w) ∧
      (∀ (i : Fin S.k) (j : S.Row),
        rowLabel (k := S.k) (s := s.val) (d := S.ratio.val) (S.words.instruction.perm w (i,j)) =
          S.read w j i) ∧
      (∀ (t : ℕ) (h : t ≤ S.r) j k,
        S.projected w (h.trans (Nat.le_succ S.r)) j = S.projected w (h.trans (Nat.le_succ S.r)) k ↔
        S.nextRows.classify ((h.trans (Nat.le_succ S.r)).trans S.wide) j =
        S.nextRows.classify ((h.trans (Nat.le_succ S.r)).trans S.wide) k) ∧
      (∀ j k, (∀ i : Fin S.k, Window.central S.p S.J S.k i.val →
        S.read w j i = S.read w k i) ↔
        S.nextRows.classify S.wide j = S.nextRows.classify S.wide k) ∧
      Injective (S.columnList w) ∧
      (∀ j, Nat.card (Refinements (S.projected w (Nat.le_succ S.r)) (S.centerList w) j) =
        S.B) ∧
      (S.u = S.r → Injective (S.centerList w)) ∧
      (S.u = S.r+1 → ∀ j, Nat.card {k : S.Row // S.centralEq w k j} = S.B ∧
        Nat.card (Refinements (S.centerList w) (S.columnList w) j) = S.B) :=
  ⟨rfl,S.mult,S.grid_dvd,S.row_counts.1,S.row_counts.2,fun w =>
    ⟨S.words.uniform w,S.receiver w,fun _ h => S.inherited_digits w h,
      fun j k => (S.center_prefix w j k).trans (S.nextRows.project_eq _ j k),
      S.column_injective w,S.center_fibers w,S.stay_center w,
      fun hu j => ⟨S.birth_rows w hu j,S.birth_columns w hu j⟩⟩⟩

theorem scheduled_words {r u : ℕ} (a : Angle) (s : Pos) (hs : s.val = Scale.rows n r)
    (h : u = r ∨ u = r+1) (J₀ : Pos) :
    let T := scheduled a s hs h J₀
    let W : Words Bits n a s := T.words
    s.val * W.ratio.val = Scale.rows (n+1) u ∧
    W.c.val = J₀.val * (2*(Scale.p (n+1))^2*(4*Scale.E (n+1))*s.val^2) ∧
    2*(Twist.blocks n a.q*J₀.val)*(Scale.p (n+1))^2 ∣ Twist.blocks n a.q * W.c.val ∧
    ∀ w : Word Bits (n+1),
      (∀ j x, Fintype.card {i : Fin T.k // W.letters w (i,j) = x} = T.k / s.val) ∧
      (∀ j, List.ofFn (fun i : Fin T.k => rowLabel (k := T.k) (s := s.val) (d := W.ratio.val)
        (W.instruction.perm w (i,j))) = T.columnList w j) ∧
      (∀ (t : ℕ) (ht : t ≤ r) j k,
        T.projected w (ht.trans (Nat.le_succ r)) j = T.projected w (ht.trans (Nat.le_succ r)) k ↔
        T.nextRows.classify ((ht.trans (Nat.le_succ r)).trans T.wide) j =
          T.nextRows.classify ((ht.trans (Nat.le_succ r)).trans T.wide) k) ∧
      (∀ j k, T.centerList w j = T.centerList w k ↔
        T.nextRows.classify T.wide j = T.nextRows.classify T.wide k) ∧
      Injective (T.columnList w) ∧
      (∀ j, Nat.card (Refinements (T.projected w (Nat.le_succ r)) (T.centerList w) j) =
        2^(4*Scale.E (n+1))) ∧
      (∀ j, Nat.card (Refinements (T.centerList w) (T.columnList w) j) =
        (Scale.size (n+1))^(u-r)) := by
  let T := scheduled a s hs h J₀
  exact ⟨actual_rows a hs h J₀,rfl,T.grid_dvd,fun w =>
    ⟨T.words.uniform w,T.instruction_list w,fun _ ht => T.inherited_digits w ht,
     T.center_digits w,T.column_injective w,T.center_fibers w,T.within_center w⟩⟩

end Stage
end ToralAbC.Nested.Scheduled
