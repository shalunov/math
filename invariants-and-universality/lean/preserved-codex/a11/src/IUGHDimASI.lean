import IUGHSeparated

/-! Two Borel pieces with finite chain components. At a fixed scale,
recurrence of a given cover color is invariant under each permitted
step of a chain. Select the first recurrent color and use the split
criterion for that color. -/
namespace IUA11
open GH Recurrent Set
open scoped Classical

theorem dimASI {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} [G.LocallyFinite]
    (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2}) {d : ℕ} (hd : Dim G d) :
    ASI G Bool := by
  intro r hr
  obtain ⟨V,mV,cV,sep,bd⟩ := covers adj hd hr
  let tag (n : ℕ) : Fin (d+1) := ⟨n % (d+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  let P (x : X) (n : ℕ) := x ∈ often (V (tag n))
  have ex (x : X) : ∃ n, P x n := by
    obtain ⟨i,h⟩ := some_often V cV x
    have he : tag i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact ⟨i.val, by unfold P; rw [he]; exact h⟩
  let pick (x : X) := Nat.find (ex x)
  have mp : Measurable pick := measurable_find ex fun n => meas_often (mV (tag n))
  have same {x y : X} (e : Near G r x y) (n : ℕ) (h : P x n) : P y n := by
    intro j
    obtain ⟨k,g,u⟩ := recurring (sep (tag n)) h j
    exact ⟨k,g,u _ e⟩
  have eq {x y : X} (e : Near G r x y) : pick x = pick y :=
    le_antisymm (Nat.find_min' (ex x) (same (near_symm e) _ (Nat.find_spec (ex y))))
      (Nat.find_min' (ex y) (same e _ (Nat.find_spec (ex x))))
  let Z (i) := often (V i)
  let g (i) (x : X) := if Split G r (Z i) (V i) x then true else false
  have mg (i) : Measurable (g i) := by
    have hm := meas_split (quantLF adj) adj (Z := fun _ => Z i) (U := fun _ => V i)
      ((meas_often (mV i)).preimage measurable_snd)
      (fun n => (mV i n).preimage measurable_snd) r
    exact Measurable.ite (hm.preimage ((measurable_const (a := (0:Par))).prodMk measurable_id))
      measurable_const measurable_const
  let c (x : X) := g (tag (pick x)) x
  have mc : Measurable c :=
    (measurable_from_prod_countable_left (f := fun t : X × ℕ => g (tag t.2) t.1)
      (fun n => mg (tag n))).comp (measurable_id.prodMk mp)
  refine ⟨fun b => {x | c x = b},fun _ => measurableSet_eq_fun mc measurable_const,
    fun x => ⟨c x,rfl⟩,?_⟩
  intro b v
  let i := tag (pick v)
  have cov (x : X) (h : x ∈ Z i) : ∃ n, Inside G r (Z i) (V i) x n := by
    obtain ⟨k,_,u⟩ := recurring (sep i) h 0
    exact ⟨k,fun y _ e => u _ e⟩
  let R := {x | x ∈ Z i ∧ (Split G r (Z i) (V i) x ↔ b = true)}
  have mem (x : X) (h : pick v = pick x) (e : c x = b) : x ∈ R := by
    have he : i = tag (pick x) := congrArg tag h
    unfold R
    rw [he]
    refine ⟨Nat.find_spec (ex x),?_⟩
    rw [← e]
    simp [c,g]
  have proj (w : X) (f : F G r {x | c x = b} v w) :
      pick v = pick w ∧ F G r R v w := by
    induction f with
    | start hv => exact ⟨rfl,.start (mem v rfl hv)⟩
    | step _ h hw ih =>
      have p := ih.1.trans (eq h)
      exact ⟨p,ih.2.step h (mem _ p hw)⟩
  exact (colors_fin G r (Z i) (V i) (sep i) cov (bd i) (b = true) v).subset
    (fun w h => (proj w h).2)

end IUA11
