import IU254CommonLimit
import IU254CellLimit
import IU254Path

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- Iterate the simultaneous refinement of all live columns, take one
reference in the nested compact bases and carry the resulting branches
to the common limit. The running cap protects every earlier mark. -/
theorem fuse_levels {L Y : Type} [MetricSpace Y] [CompleteSpace Y]
    {I : CellBase L → Set (Set Y)} {W : Set ((CellBase L × Y) × Witness)}
    (hI : SigmaIdealField I) (hW : IsClosed W) {R : Set (CellBase L × Y)}
    (hR : projectionAt W emptyWord = R) (hpos : ∀ x, {y | (x,y) ∈ R} ∉ I x)
    (e : ℕ ≃ (L × ℕ) × ℕ)
    (hstep : ∀ (n : ℕ) (l : Level I W), ∃ (l' : Level I W) (s : SlotIndex L) (k : ℕ),
      s.1 = (e n).1 ∧ max n l.cap ≤ s.2.1 ∧ s.2.1 ≤ k ∧ l'.cap = k+1 ∧
      l'.base ⊆ l.base ∧ l'.target ⊆ l.target ∧
      (∀ y ∈ l'.target, ∀ z ∈ l'.target, dist y z < 1 / ((n:ℝ)+1)) ∧
      (∀ d ∈ l'.base, slotShift s d.2 s.1 k = true) ∧
      (∀ x, ∃ i, l'.word (l'.idx x) = child (l.word (l.idx x)) i) ∧
      ∀ d x i j, l'.cols d (l'.idx x) i j = Bool.xor (l.cols d (l.idx x) i j)
        (if x (e n).1 (e n).2 then slotShift s d.2 i j else false)) :
    ∃ r : CellBase L → CellBase L, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧ ∃ y, ∀ x, (r x,y) ∈ R := by
  classical
  obtain ⟨root,hroot,hid⟩ := initial_level hI hR hpos
  choose advance slot mark hcell hbound hle hcap hbase htgt hdiam hbit hword hrec using hstep
  let l : ℕ → Level I W := Nat.rec (motive := fun _ => Level I W) root advance
  let s (n : ℕ) := slot n (l n)
  let m (n : ℕ) := mark n (l n)
  let A (n : ℕ) := (l n).base
  let U (n : ℕ) := (l n).target
  let p (n : ℕ) (x : CellBase L) := (l n).word ((l n).idx x)
  let v (n : ℕ) (x : CellBase L) (d : Parameters L) := (l n).cols d ((l n).idx x)
  have above (n : ℕ) : (l n).cap ≤ (s n).2.1 :=
    (le_max_right _ _).trans (hbound n (l n))
  have stepCap (n : ℕ) : (l (n+1)).cap = m n + 1 := hcap n (l n)
  have monoCap : Monotone (fun n => (l n).cap) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stepCap]
    exact ((above n).trans (hle n (l n))).trans (Nat.le_succ _)
  have later (n k : ℕ) (h : n < k) : m n < (s k).2.1 := by
    change m n + 1 ≤ (s k).2.1
    rw [← stepCap]
    exact (monoCap h).trans (above k)
  obtain ⟨d,hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n => hbase n (l n)) (fun n => (l n).ne) (l 0).clopen.isClosed.isCompact
    (fun n => (l n).clopen.isClosed)
  have hdA : ∀ n, d ∈ A n := mem_iInter.1 hd
  obtain ⟨r,hr,hi,heq,hlim⟩ := cell_limit e (fun n x => v n x d) s m d (hid d)
    (fun n => hrec n (l n) d) (fun n => hcell n (l n))
    (fun n => (le_max_left _ _).trans (hbound n (l n)))
    (fun n => hbit n (l n) d (hdA (n+1))) later
  refine ⟨r,hr,hi,heq,common_limit hW hR r v d p A U (fun n => (l n).clopen.isOpen)
    hdA (fun n x => (l n).cont ((l n).idx x)) hlim hroot
    (fun n => hword n (l n)) (fun n => htgt n (l n)) (fun n => hdiam n (l n)) ?_⟩
  intro n
  have hz : (Iio (0 : Ordinal.{0})).Countable := by simp
  filter_upwards [(l n).pos 0 hz] with b hb
  intro hbA
  have hne : {y | y ∈ U n ∧ ∀ i, ((l n).cols b i,y) ∈ stage W 0 ((l n).word i)}.Nonempty := by
    apply nonempty_iff_ne_empty.2
    exact fun he => hb hbA (he.symm ▸ hI.empty b.1)
  obtain ⟨y,hy,hm⟩ := hne
  exact ⟨y,hy,fun x => hm ((l n).idx x)⟩

#print axioms fuse_levels

end InvariantsUniversality.LeastSupports.IdealField
