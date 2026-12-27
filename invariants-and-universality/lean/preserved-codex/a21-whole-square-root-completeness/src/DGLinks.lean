import DGUniform

/-! Tests at birth and at later stages on the actual unprojected
row labels returned by the instruction, with full skew readback. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances)
variable {n t : ℕ}

def older (n : ℕ) (j : Row T (n+1)) (z : Sites T e n) : Row T n :=
  finCongr (actual_size T e n) (read T e n j z)

theorem older_code (n : ℕ) (j : Row T (n+1)) (z : Sites T e n) :
    code T n (older T e n j z) =
      (actual T e n).F.oldCode (stream T (actual T e n) (code T (n+1) j) z) := by
  rw [older,read_eq]
  rfl

theorem inherits (h : t ≤ Variable.rank T n) (j k : Row T (n+1)) :
    π T (h.trans (inc T n)) j = π T (h.trans (inc T n)) k ↔
      ∀ z, π T h (older T e n j z) = π T h (older T e n k z) := by
  rw [← (expose T (h.trans (inc T n))).injective.eq_iff,expose_row,expose_row]
  simp only [← (expose T h).injective.eq_iff,expose_row,older_code]
  let B := actual T e n
  have aux := cell_prefix T B (t:=t) h (code T (n+1) j) (code T (n+1) k)
  constructor
  · intro he z
    obtain ⟨⟨c,x⟩,rfl⟩ := finProdFinEquiv.surjective z
    exact (aux c).mpr he x
  · intro he
    exact (aux B.beginCell).mp (fun z => he _)

theorem centers {a : Angle} {s : Pos} (B : Bank n a s) (j k : B.Out) :
    (∀ z : B.Col, Window.central B.F.grid.p B.F.grid.J B.k z.val →
        stream T B j z = stream T B k z) ↔ trim B.F.grid.wide j = trim B.F.grid.wide k := by
  rw [← B.central_iff]
  constructor
  · intro he c hc
    exact (cell_iff T B j k c).mp (fun z => he _ ((B.window c z).mpr hc))
  · intro he z hz
    obtain ⟨⟨c,w⟩,rfl⟩ := finProdFinEquiv.surjective z
    exact (cell_iff T B j k c).mpr (he c ((B.window c w).mp hz)) w

theorem at_split (h : Variable.rank T n+1 ≤ Variable.rank T (n+1)) (j k : Row T (n+1)) :
    π T h j = π T h k ↔
    ∀ z : Sites T e n, Window.central (Scale.p (n+1)) (actual T e n).F.grid.J
      (actual T e n).k z.val → older T e n j z = older T e n k z := by
  rw [← (expose T h).injective.eq_iff,expose_row,expose_row]
  simp only [older,read_eq,(finCongr (actual_size T e n)).injective.eq_iff]
  exact (centers T (actual T e n) (code T (n+1) j) (code T (n+1) k)).symm

theorem skew_read (ht : t+1 ≤ Variable.rank T n) (j k : Row T (n+1))
    {g : Branch.Vector} (hg : present T n t g) (he : responds T ht j k g) (z : Sites T e n) :
    π T ht (older T e n k z) =
      move T ht g (π T ht (older T e n j (toggle (parity g) z))) := by
  have hh := congrArg (expose T (ht.trans (inc T n))) he
  rw [expose_row,move_view,expose_row] at hh
  apply (expose T ht).injective
  rw [move_view,expose_row,expose_row,older_code,older_code]
  exact signed_skew T (actual T e n) ht hg (code T (n+1) j) (code T (n+1) k) hh z

theorem lookup (n : ℕ) : Injective (twisted T e n) := by
  induction n with
  | zero =>
    intro j k h
    rw [twisted,twisted] at h
    exact (finCongr Scale.initial).injective (Sum.inl.inj (List.cons.inj h).1)
  | succ n ih =>
    intro j k h
    rw [twisted,twisted] at h
    apply site_inj T e n
    have hh := Decoration.twist_inj (n:=n) (a:=angleAt T e n) (c:=(actual T e n).c.val)
      (l:=copies T e n) (at_least_two T e n) (fun z => size_twisted T e n (fromSite T e n j z))
      (fun z => size_twisted T e n (fromSite T e n k z)) h
    exact funext fun z => ih (congrFun hh z)

end ToralAbC.Nested.DualGauge
