import IU634Charts

/-! # Finite-word extension in Lemma 6.3.4
Each new demand extends the current words independently at its distinct
addresses, using density. Openness then secures the demand on a finite
square, so all previously secured demands survive subsequent extensions.
-/

namespace InvariantsUniversality.Chapter6.Thinning
open Set

private theorem box_isOpen {S : Set (ℕ × Bool)} (m : ℕ) (x : ↥S → C) :
    IsOpen {y | Box m x y} := by
  let F : Set ↥S := {s | s.val.1 < m}
  have hf : F.Finite := by
    have h := (finite_lt_nat m).prod (finite_univ : (univ : Set Bool).Finite)
    exact (h.preimage (f := fun s : ↥S => s.val) Subtype.val_injective.injOn).subset
      (fun _ hs => ⟨hs, trivial⟩)
  have he : {y | Box m x y} = F.pi (fun s => PiNat.cylinder (x s) m) := by
    ext y
    exact ⟨fun h s hs => PiNat.mem_cylinder_iff.mpr (h s hs),
      fun h s hs => PiNat.mem_cylinder_iff.mp (h s hs)⟩
  rw [he]
  exact isOpen_set_pi hf fun s _ => PiNat.isOpen_cylinder (fun _ => Bool) (x s) m

private theorem box_inside {S : Set (ℕ × Bool)} {U : Set (↥S → C)}
    (ho : IsOpen U) {x : ↥S → C} (hx : x ∈ U) :
    ∃ m, ∀ y, Box m x y → y ∈ U := by
  classical
  obtain ⟨F, V, hV, hF⟩ := isOpen_pi_iff.mp ho x hx
  have digits (s) (hs : s ∈ F) :
      ∃ k : ℕ, ∀ z : C, (∀ i < k, z i = x s i) → z ∈ V s := by
    obtain ⟨G, W, hW, hG⟩ := isOpen_pi_iff.mp (hV s hs).1 (x s) (hV s hs).2
    refine ⟨G.sup id + 1, fun z hz => hG fun i hi => ?_⟩
    have hi' : i < G.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [hz i hi']
    exact (hW i hi).2
  let width (s : ↥S) := if h : s ∈ F then (digits s h).choose else 0
  let row (s : ↥S) := s.val.1
  refine ⟨max (F.sup row + 1) (F.sup width), fun y hy => hF fun s hs => ?_⟩
  have hrow : row s ≤ F.sup row := Finset.le_sup hs
  have hw : width s ≤ F.sup width := Finset.le_sup hs
  have hlen : (digits s hs).choose ≤ F.sup width := by
    simpa only [width, dite_eq_left (show s ∈ F from hs)] using hw
  exact (digits s hs).choose_spec (y s) fun i hi =>
    hy s ((Nat.lt_succ_of_le hrow).trans_le (le_max_left ..)) i
      (hi.trans_le (hlen.trans (le_max_right ..)))

/-- Extend the words once. Keep the already fixed square in every bank,
including addresses shared with other demands. -/
private theorem extendWords {K : Type} (d : Demand K) {cut m : ℕ} (hm : cut ≤ m)
    (b : (ℕ × K) → C) :
    ∃ (k : ℕ) (b' : (ℕ × K) → C), m ≤ k ∧
      (∀ a, a.1 < m → ∀ i < m, b' a i = b a i) ∧
      ∀ z, Box k (d.read cut b') z → z ∈ d.U := by
  obtain ⟨y, hy, hbox⟩ := d.hd.exists_mem_open (box_isOpen m (d.read cut b))
    ⟨d.read cut b, fun _ _ _ _ => rfl⟩
  obtain ⟨k, hk⟩ := box_inside d.ho hy
  let b' (a : ℕ × K) (i : ℕ) : Bool :=
    if a.1 < m ∧ i < m then b a i else Function.extend d.addr y b a i
  have keep (a) (ha : a.1 < m) (i) (hi : i < m) : b' a i = b a i :=
    ite_eq_left ⟨ha, hi⟩
  have he : d.read cut b' = y := by
    funext s i
    by_cases hold : s.val.1 < m ∧ i < m
    · refine Eq.trans ?_ (hbox s hold.1 i hold.2).symm
      simp only [Demand.read, keep (d.addr s) (by rw [d.row]; exact hold.1) i hold.2]
    · have hn : ¬ (s.val.1 < cut ∧ i < cut) :=
        fun h => hold ⟨h.1.trans_le hm, h.2.trans_le hm⟩
      simp only [Demand.read, ite_eq_right hn, b', d.row, ite_eq_right hold, d.inj.extend_apply]
  refine ⟨max m k, b', le_max_left .., keep, fun z hz => hk z ?_⟩
  rw [he] at hz
  exact fun s hs i hi => hz s (hs.trans_le (le_max_right ..)) i (hi.trans_le (le_max_right ..))

/-- Process finitely many demands in succession and pad to one common
square. There is no finiteness restriction on a chart's selected rows. -/
theorem finiteBank {K I : Type} [Finite I] (cut : ℕ) (d : I → Demand K) :
    ∃ (m : ℕ) (bank : (ℕ × K) → C), cut ≤ m ∧
      ∀ a : I, ∀ y, Box m ((d a).read cut bank) y → y ∈ (d a).U := by
  classical
  let := Fintype.ofFinite I
  have process (F : Finset I) :
      ∃ (m : ℕ) (bank : (ℕ × K) → C), cut ≤ m ∧
        ∀ a ∈ F, ∀ y, Box m ((d a).read cut bank) y → y ∈ (d a).U := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨cut, fun _ _ => false, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a F _ ih =>
      obtain ⟨m, b, hm, hb⟩ := ih
      obtain ⟨k, b', hk, keep, ha⟩ := extendWords (d a) hm b
      refine ⟨k, b', hm.trans hk, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ha
      intro y hy
      apply hb t ht y
      intro s hs i hi
      rw [hy s (hs.trans_le hk) i (hi.trans_le hk)]
      have hrow : ((d t).addr s).1 < m := by rw [(d t).row]; exact hs
      simp only [Demand.read, keep _ hrow _ hi]
  obtain ⟨m, b, hm, hb⟩ := process Finset.univ
  exact ⟨m, b, hm, fun a => hb a (Finset.mem_univ a)⟩

end InvariantsUniversality.Chapter6.Thinning
