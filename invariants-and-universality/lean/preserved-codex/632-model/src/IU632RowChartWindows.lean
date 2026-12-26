import IU632Row
import IU632Bound

/-! A schedule of disjoint intervals for four interleaved streams.
The index of the next selected wall is four times the previous endpoint. -/
namespace InvariantsUniversality.Chapter6.InternalJ.RowChart
open IU823FO IU823FO.TraceP Classical
noncomputable section
universe u
variable {M : Model.{u}} {w : Fn M} {a b i j : N M}
set_option maxHeartbeats 600000

def lane (i d : N M) := if d = 0 then ev i else S (ev i)
def addr (j c side : N M) := lane (lane j c) side

private theorem lane_ge (j d : N M) : j ≤ lane j d := by
  unfold lane
  split
  · exact leP _ _
  · exact ll (leP _ _) (.inr (next _))

private theorem lane_lt {i j : N M} (h : i < j) (d : N M) : lane i d < ev j := by
  unfold lane
  split
  · exact trans (next _) (evlt h)
  · exact evlt h

def advance (w : Fn M) (_ k : N M) := lo (w (S (ev (ev k))))
def wall (w : Fn M) : Fn M := iter 0 (advance w)
def index (w : Fn M) (i : N M) := ev (ev (wall w i))
def Window (w : Fn M) (i j : N M) := wall w i ≤ j ∧ j < wall w (S i)

private theorem step_def (hw : Chain w) : Step (advance w) := by
  intro Γ A i k _ hk
  exact ((FnV.fixed hw.internal).call ((hk.add hk).add (hk.add hk)).s).lo

theorem wall_inside (hw : Chain w) : Inside (wall w) :=
  graph_exists (Num.iter (s := fun _ => advance w) (Num.const _) (Num.norm (V.root M))
    (step_def hw (Num.norm (V.last _).up) (Num.norm (V.last _))))

theorem wall_next (hw : Chain w) (i : N M) :
    wall w (S i) = lo (w (S (index w i))) := iter_succ _ (step_def hw) _

private theorem wall_index (w : Fn M) (i : N M) : wall w i ≤ index w i :=
  ll (leP _ _) (leP _ _)

theorem wall_lt (hw : Chain w) (i : N M) : wall w i < wall w (S i) := by
  rw [wall_next hw]
  exact llt (ll (wall_index w i) (hw.size _)) (hw.more _)

theorem wall_ge (hw : Chain w) (i : N M) : i ≤ wall w i := by
  apply D.ind (r := fun i => i ≤ wall w i) _ (zle _) _ i
  · rw [← (wall_inside hw).graph.fun_eq]
    fd
  · exact fun n hn => Sle.mpr (llt hn (wall_lt hw n))

theorem index_ge (hw : Chain w) (i : N M) : i ≤ index w i :=
  ll (wall_ge hw i) (wall_index _ _)

theorem wall_mono (hw : Chain w) (e : a ≤ b) : wall w a ≤ wall w b := by
  apply D.ind (r := fun k => a ≤ k → wall w a ≤ wall w k) _ _ _ b e
  · rw [← (wall_inside hw).graph.fun_eq]
    fd
  · intro h
    rw [anti h (zle _)]
    exact refl _
  · intro k ih h
    rcases h with h|h
    · rw [h]
      exact refl _
    · exact .inr (llt (ih (ltS.mp h)) (wall_lt hw k))

theorem unique (hw : Chain w) (ha : Window w a j) (hb : Window w b j) : a = b :=
  anti ((total _ _).resolve_right fun e => nlt (ll (wall_mono hw (Sle.mpr e)) ha.1) hb.2)
    ((total _ _).resolve_right fun e => nlt (ll (wall_mono hw (Sle.mpr e)) hb.1) ha.2)

private theorem window_of (hw : Chain w) {c d : N M}
    (low : lo (w (index w i)) < addr j c d) (high : addr j c d < lo (w (S (index w i)))) :
    Window w i j := by
  refine ⟨(total _ _).resolve_right ?_, ?_⟩
  · intro e
    have lt : addr j c d < index w i := lane_lt (lane_lt e c) d
    exact nlt (ll (.inr lt) (hw.size _)) low
  · rw [wall_next hw]
    exact llt (ll (lane_ge _ _) (lane_ge _ _)) high

def Reads (w : Fn M) (i c d : N M) (x : Real M) :=
  ∀ j, Window w i j → bit x j = bool (lim w (addr j c d))

private theorem joined (x y : Real M) (i d : N M) :
    bit (IU823FO.join x y) (lane i d) = if d = 0 then bit x i else bit y i := by
  unfold lane
  split
  · exact (join_spec x y i).1
  · exact (join_spec x y i).2

/-- If each stream reads its assigned projection, the fourfold join matches
the entire designated open wall interval. -/
theorem four_reads (hw : Chain w) {x y z t : Real M}
    (hx : Reads w i 0 0 x) (hy : Reads w i 1 0 y)
    (hz : Reads w i 0 1 z) (ht : Reads w i 1 1 t) :
    ∀ p, lo (w (index w i)) < p → p < lo (w (S (index w i))) →
      bit (four x y z t) p = bool (look (w (S (index w i))) p) := by
  have decomp (p : N M) : ∃ j c, (c = 0 ∨ c = 1) ∧ p = lane j c := by
    rcases parity p with ⟨j, rfl|rfl⟩
    · exact ⟨j, 0, .inl rfl, by simp only [lane, ite_true]⟩
    · exact ⟨j, 1, .inr rfl, by rw [lane, ite_eq_right nz]⟩
  intro p low high
  rw [← hw.readout high]
  obtain ⟨k, d, hd, rfl⟩ := decomp p
  obtain ⟨j, c, hc, rfl⟩ := decomp k
  have hj := window_of (c := c) (d := d) hw low high
  rw [four, joined, joined, joined]
  rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp only [ite_true, ite_eq_right nz] <;>
    first | exact hx j hj | exact hy j hj | exact hz j hj | exact ht j hj

end
end InvariantsUniversality.Chapter6.InternalJ.RowChart
