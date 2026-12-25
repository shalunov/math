import GH.Quant
import GH.Color
import GH.Enlarge

namespace GH
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X}
abbrev Par := ℕ → ℕ
def Joint (Y : Par → Set X) := MeasurableSet {p : Par × X | p.2 ∈ Y p.1}

def spread (G : SimpleGraph X) (r : ℕ) (D Y : Set X) : ℕ → Set X
  | 0 => D ∩ Y
  | n+1 => D ∩ thick G r (spread G r D Y n)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem spread_iff {r : ℕ} {D Y : Set X} {v : X} :
    (∃ n, v ∈ spread G r D Y n) ↔ ∃ w ∈ Y, F G r D v w := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing v with
    | zero => exact ⟨v, h.2, .start h.1⟩
    | succ n ih =>
      obtain ⟨hv, u, hu, d⟩ := h
      obtain ⟨w, hw, f⟩ := ih hu
      exact ⟨w, hw, (F.step (.start hv) d f.left).trans f⟩
  · rintro ⟨w, hw, f⟩
    replace f := f.symm
    induction f with
    | start h => exact ⟨0, h, hw⟩
    | step _ d hu ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, hu, _, hn, near_symm d⟩

variable (q : Quant G) (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
include q adj

theorem meas_thick {r : Par → ℕ} {Y : Par → Set X} (hr : Measurable r) (h : Joint Y) :
    Joint (fun x => thick G (r x) (Y x)) := by
  unfold Joint thick
  simp only [Set.mem_ofPred_eq]
  refine q.ex measurable_snd (fun _ _ e => near_reach e.2)
    ((h.preimage (measurable_fst.fst.prodMk measurable_snd)).inter ?_)
  have b := MeasurableSet.iUnion fun n => (measurableSet_eq_fun
    (hr.comp (measurable_fst.fst : Measurable (fun p : (Par × X) × X => p.1.1)))
    (measurable_const (a := n))).inter ((meas_near q adj n).preimage
      (measurable_fst.snd.prodMk measurable_snd))
  exact b.congr (Set.ext fun _ => by simp; rfl)

theorem meas_S {a : Par → ℕ} {D Y : Par → Set X} (ha : Measurable a)
    (hd : Joint D) (hy : Joint Y) : Joint (fun x => S G (a x) (D x) (Y x)) := by
  have h2 : Measurable (fun x => 2*a x) := (measurable_of_countable (f := fun n => 2*n)).comp ha
  let V := fun x => thick G (2*a x) (D x)
  have hV : Joint V := meas_thick q adj h2 hd
  have b (n) : Joint (fun x => spread G (2*a x) (V x) (Y x) n) := by
    induction n with
    | zero => exact hV.inter hy
    | succ n ih => exact hV.inter (meas_thick q adj h2 ih)
  refine hy.union ?_
  change MeasurableSet {p : Par × X | ∃ w ∈ Y p.1, F G (2*a p.1) (V p.1) p.2 w}
  simp only [← spread_iff, Set.ofPred_exists]
  exact MeasurableSet.iUnion b

theorem meas_U {A : Par → ℕ → ℕ} {W : Par → ℕ → Set X}
    (ha : ∀ i, Measurable fun x => A x i) (hw : ∀ i, Joint fun x => W x i) (j : ℕ) :
    Joint fun x => U G (A x) (W x) j := by
  have b (n) (Y : Par → Set X) (hy : Joint Y) :
      Joint fun x => enlarge G (A x) (W x) (j%2) n (Y x) := by
    induction n generalizing Y with
    | zero => exact hy
    | succ n ih =>
      simp only [enlarge]
      apply ih
      by_cases e : n%2 = j%2
      · simp only [ite_eq_left e]
        exact meas_S q adj (ha n) (hw n) hy
      · simp only [ite_eq_right e]
        exact hy
  exact b j _ (hw j)

theorem meas_split {Z : Par → Set X} {U : Par → ℕ → Set X} (hz : Joint Z)
    (hu : ∀ i, Joint fun x => U x i) (r : ℕ) :
    Joint (fun x => {v | Split G r (Z x) (U x) v}) := by
  change MeasurableSet {p : Par × X | ∃ i, Divides G r (Z p.1) (U p.1) p.2 i}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hit (Y : Par → Set X) (hy : Joint Y) :=
    meas_thick q adj (measurable_const (a := r)) (Y := fun x => Z x ∩ Y x) (hz.inter hy)
  refine ((hit _ (hu i)).inter (hit (fun x => (U x i)ᶜ) (hu i).compl)).congr (Set.ext fun p => ?_)
  change (∃ w, (w ∈ Z p.1 ∧ w ∈ U p.1 i) ∧ Near G r p.2 w) ∧
    (∃ w, (w ∈ Z p.1 ∧ w ∉ U p.1 i) ∧ Near G r p.2 w) ↔ Divides G r (Z p.1) (U p.1) p.2 i
  simp [Divides, Hits, Inside, and_left_comm, and_comm]

end GH
