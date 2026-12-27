import DGSigned

/-! The terminal time series is unchanged, including both margins,
and still enforces the strict probe test and half-overlap exclusion. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

theorem terminal_select (j : B.Out) (c : B.Cell) (b : Bool) :
    B.select (useChart T B b j) c B.lastIx = B.select j c B.lastIx := by
  have hs : B.F.r ≤ (B.F.grid.visible (B.block c) B.lastIx).val := by
    by_cases hm : B.F.grid.middle (B.block c)
    · erw [B.F.grid.central_visible _ hm]; exact le_rfl
    · erw [B.F.grid.margin_visible _ hm,Fin.val_last]
      have := B.F.step
      exact this.elim (fun h => h.ge) (fun h => (Nat.le_succ _).trans h.ge)
  exact ite_eq_right (not_and.mpr fun _ => not_lt.mpr hs)

theorem terminal_signal (j : B.Out) (z : B.Col) :
    B.topAt B.lastIx (stream T B j z) = B.topAt B.lastIx (B.emit j z) := by
  obtain ⟨⟨c,x⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [at_cell,B.at_cell,Channel.Bank.topAt,Channel.Bank.topAt,B.field,B.field]
  simp only [Channel.Bank.axis,Channel.Bank.idAt,terminal_select]

theorem test_stream (j : B.Out) (p : Fin (List.ofFn (stream T B j)).length) :
    B.topAt B.lastIx ((List.ofFn (stream T B j)).get p) =
      Channel.stream (radix n) 1 (B.extendId j B.lastIx) p.val := by
  let z := Fin.cast List.length_ofFn p
  have he : (List.ofFn (stream T B j)).get p = stream T B j z := List.get_ofFn _ _
  rw [he,terminal_signal]
  let q : Fin (B.line j).length :=
    ⟨p.val,p.isLt.trans_eq (List.length_ofFn.trans (B.line_length j).symm)⟩
  have hq : (B.line j).get q = B.emit j z := List.get_ofFn _ _
  rw [← hq]
  exact B.read_stream j B.lastIx (fun _ => B.sign_last _) q

theorem test_chart (i : Fin (n+1)) :
    1-4/(radix n:ℝ) ≤ fbar (List.ofFn (stream T B 0))
      (List.ofFn (stream T B (trial n _ i))) := by
  apply strict_distance (s:=radix n) (N:=B.ranks) (t:=1)
    ((by decide : 8 ≤ 4096).trans (big n)) (by decide) B.cells_pos
    List.length_ofFn List.length_ofFn (B.extendId 0 B.lastIx)
    (B.extendId (trial n _ i) B.lastIx)
  intro x y he
  refine ⟨?_,?_⟩
  · exact (test_stream T B 0 x).symm.trans
      ((congrArg (B.topAt B.lastIx) he).trans (test_stream T B (trial n _ i) y))
  · intro eq
    exact probe_key i (Fin.last B.F.u) (B.id_fields eq).2.1.symm

theorem sync (j k : B.Out) (u m : ℕ) (hu : 0 < u) (hend : u+m ≤ B.cells*B.L)
    (hm : B.cells*B.L/2 ≤ m)
    (he : ∀ i < m, ∀ hx : u+i < B.cells*B.L, ∀ hy : i < B.cells*B.L,
      stream T B j ⟨u+i,hx⟩ = stream T B k ⟨i,hy⟩) : False := by
  have ht : 8 ≤ radix n := (by decide : 8 ≤ 4096).trans (big n)
  have hL := B.Lpos
  have h₁ : B.L ≤ m := by
    have hh := Nat.mul_le_mul_right B.L B.cells_four
    omega
  have eq (i : ℕ) (hi : i < B.L) : B.inspect j (u+i) = B.inspect k i := by
    have hx : u+i < B.cells * B.L := by omega
    have hy : i < B.cells * B.L := by omega
    rw [Channel.Bank.inspect,Channel.Bank.inspect,dite_eq_left hx,dite_eq_left hy,
      ← terminal_signal T B,← terminal_signal T B,he i (hi.trans_le h₁) hx hy]
  let d : B.Cell := ⟨(u+B.L/2)/B.L,(Nat.div_lt_iff_lt_mul hL).mpr (by omega)⟩
  have ha := B.on_cell k B.beginCell
  rw [show B.beginCell.val = 0 from rfl,mul_zero] at ha
  have hlow : B.L*d.val ≤ u+B.L/2 := Nat.mul_div_le _ _
  have hhigh : u+B.L/2 < B.L*d.val+B.L := by
    have := Nat.div_add_mod (u+B.L/2) B.L
    have := Nat.mod_lt (u+B.L/2) hL
    unfold d
    dsimp only
    omega
  have hq := Slide.locate ht (by decide : 0 < 1) (B.on_cell j d) ha le_rfl
    (fun _ => rfl) hlow hhigh eq
  have hd : d = B.beginCell := B.term_detect hq
  rw [hd,show B.beginCell.val = 0 from rfl,mul_zero] at hhigh
  rw [hd] at hq
  have hb := B.on_cell j B.secondCell
  rw [show B.secondCell.val = 1 from rfl,mul_one] at hb
  exact Slide.cross ht (by decide : 0 < 1) ha hb
    (by rw [← hq]; exact B.rising j) hu (by change u < B.L; omega) eq

end ToralAbC.Nested.DualGauge
