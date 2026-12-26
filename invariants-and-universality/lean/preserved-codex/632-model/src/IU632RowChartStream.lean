import IU632RowChartWindows

/-! Each input index receives a bounded family of disjoint windows. The last
one copies its bit and the others read projections of the common word. -/
namespace InvariantsUniversality.Chapter6.InternalJ.RowChart
open IU823FO IU823FO.TraceP Classical
noncomputable section
universe u
variable {M : Model.{u}} {w : Fn M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def last (M : Model.{u}) : N M := S (cp 1 1)
def flip (d : N M) : N M := if d = 0 then 1 else 0

/-- In an active window the label d is the pair of the expected first
bit and the side of the comparison. Mode 0 serves the variable stream,
mode 1 the two fixed streams on the opposite side. -/
def sample (w : Fn M) (m d b j : N M) :=
  if d = last M then b
  else if m = 0 then lim w (addr j (if b = lo d then 0 else 1) (hi d))
  else lim w (addr j b (flip (hi d)))

def display (w : Fn M) (m : N M) (x : Real M) (j : N M) :=
  pick 0 fun e => ∃ i d : N M, d ≤ last M ∧ Window w (cp i d) j ∧
    e = sample w m d (bit x i) j

def stream (w : Fn M) (m : N M) (x : Real M) := tape (display w m x)

section
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i d b j : Γ → N M}

private theorem numLane (hi : Num A i) (hd : Num A d) :
    Num A (fun a => lane (i a) (d a)) :=
  Num.cond (hd.eq (Num.const _)) (hi.add hi) (hi.add hi).s

private theorem numSample (hw : Chain w) (m : N M) (hd : Num A d) (hb : Num A b)
    (hj : Num A j) : Num A (fun a => sample w m (d a) (b a) (j a)) := by
  unfold sample lim addr flip
  rw [← hw.internal.graph.fun_eq]
  repeat' first | with_reducible apply numLane | fo7

private theorem numBit (hx : RV A x) (hi : Num A i) :
    Num A (fun a => bit (x a) (i a)) := hx.bit.call hi

theorem fn_display (hw : Chain w) (m : N M) (hx : RV A x) :
    FnV A (fun a => display w m (x a)) := by
  unfold FnV display Window
  rw [← (wall_inside hw).graph.fun_eq]
  apply Num.pick
  repeat' first | with_reducible apply numSample hw m | with_reducible apply numBit | fo7
  exact hx.up.up.up.up

end

theorem stream_acts (hw : Chain w) (m : N M) : Acts (stream w m) :=
  acts_of_rv (fn_display hw m (RV.view (V.root M))).tape

theorem stream_at (hw : Chain w) (m : N M) (x : Real M)
    {i d j : N M} (hd : d ≤ last M) (hj : Window w (cp i d) j) :
    bit (stream w m x) j = bool (sample w m d (bit x i) j) := by
  have h : Inside (display w m x) :=
    (fn_display (A := base M) hw m (RV.const x)).internal M.empty
  rw [stream, h.bit_tape]
  apply congrArg bool
  unfold display
  apply pick_spec ⟨i, d, hd, hj, rfl⟩
  rintro e ⟨u, v, _, hv, rfl⟩
  obtain ⟨rfl, rfl⟩ := cp_inj (unique hw hv hj)
  rfl

/-- Inputs that agree beyond n can only affect windows at bounded indices.
Reading the last window for i recovers the original bit at i. -/
theorem stream_reduces (hw : Chain w) (m : N M) : Reduces (stream w m) := by
  intro x y
  have copy (z : Real M) (i : N M) :
      bit (stream w m z) (wall w (cp i (last M))) = bit z i := by
    rw [stream_at hw m z (refl _) ⟨refl _, wall_lt hw _⟩, sample, ite_eq_left rfl, bit_bool]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun i hi => ?_⟩
    rw [← copy x i, ← copy y i]
    exact hn _ (ll hi (ll (cpL _ _) (wall_ge hw _)))
  · rintro ⟨n, hn⟩
    refine ⟨wall w (S (cp n (last M))), fun j hj => ?_⟩
    have eq : display w m x j = display w m y j := by
      unfold display
      apply congrArg (pick 0)
      funext e
      apply propext
      refine exists_congr fun i => exists_congr fun d => and_congr_right fun hd =>
        and_congr_right fun t => ?_
      have hi : n ≤ i := (total n i).resolve_right fun lt =>
        nlt (ll (wall_mono hw (monoS (cp_mono (.inr lt) hd))) hj) t.2
      rw [hn i hi]
    have ins (z : Real M) : Inside (display w m z) :=
      (fn_display (A := base M) hw m (RV.const z)).internal M.empty
    rw [stream, stream, (ins x).bit_tape, (ins y).bit_tape, eq]

end
end InvariantsUniversality.Chapter6.InternalJ.RowChart
