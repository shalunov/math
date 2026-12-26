import IU923Base

/-! Free coordinates in §9.2.3. The rank is evaluated separately in each
column of each row. All the forward maps use bounded counts, even for
conditions that are not legal. Legality guarantees a total inverse. -/

namespace IU923

open Nat (pair)

def fits (q : Q) (z : W) : Prop := ∀ i j b, q i j = some b → z i j = b

/-- The number of free positions strictly before k in column m of row i. -/
def freeRank (q : Q) (i m k : ℕ) : ℕ :=
  Nat.count (fun t => q i (pair m t) = none) k

def sourceCol (q : Q) (i j : ℕ) : ℕ :=
  pair j.unpair.1 (freeRank q i j.unpair.1 j.unpair.2)

def fill (q : Q) (x : W) : W := fun i j => (q i j).getD (x i (sourceCol q i j))

def overlay (q r : Q) : Q := fun i j => (q i j).or (r i (sourceCol q i j))

theorem fits_fill (q : Q) (x : W) : fits q (fill q x) := by
  intro i j b hb
  simp [fill, hb]

theorem overlay_extends (q r : Q) : extendsQ (overlay q r) q := by
  intro i j b hb
  simp [overlay, hb]

theorem sourceCol_pair (q : Q) (i m k : ℕ) :
    sourceCol q i (pair m k) = pair m (freeRank q i m k) := by
  simp [sourceCol]

theorem freeRank_succ (q : Q) (i m k : ℕ) :
    freeRank q i m (k + 1) = freeRank q i m k + if q i (pair m k) = none then 1 else 0 :=
  Nat.count_succ _ k

theorem freeRank_overlay (q r : Q) (i m k : ℕ) :
    freeRank (overlay q r) i m k = freeRank r i m (freeRank q i m k) := by
  induction k with
  | zero => simp [freeRank]
  | succ k ih =>
    rw [freeRank_succ, ih, freeRank_succ q]
    cases h : q i (pair m k) <;> simp [overlay, sourceCol_pair, h, freeRank_succ]

theorem sourceCol_overlay (q r : Q) (i j : ℕ) :
    sourceCol (overlay q r) i j = sourceCol r i (sourceCol q i j) := by
  rw [← Nat.pair_unpair j, sourceCol_pair, freeRank_overlay, sourceCol_pair, sourceCol_pair]

theorem fill_overlay (q r : Q) (x : W) : fill (overlay q r) x = fill q (fill r x) := by
  funext i j
  simp only [fill, sourceCol_overlay, overlay]
  cases q i j <;> rfl

theorem overlay_assoc (q r s : Q) : overlay (overlay q r) s = overlay q (overlay r s) := by
  funext i j
  simp only [sourceCol_overlay, overlay]
  cases q i j <;> rfl

/-- From any starting position, the next free slot has the current rank. -/
private theorem next_rank {p : ℕ → Prop} [DecidablePred p]
    (hp : {k | p k}.Infinite) (a : ℕ) : ∃ k, p k ∧ Nat.count p k = Nat.count p a := by
  have h : ∃ t, p (a + t) := by
    obtain ⟨k, hk, hlt⟩ := hp.exists_gt a
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    exact ⟨t, hk⟩
  refine ⟨a + Nat.find h, Nat.find_spec h, ?_⟩
  rw [Nat.count_add, Nat.add_eq_left]
  exact Nat.count_iff_forall_not.mpr fun _ ht => Nat.find_min h ht

theorem freeRank_onto {q : Q} (hq : legal q) (i m n : ℕ) :
    ∃ k, q i (pair m k) = none ∧ freeRank q i m k = n := by
  induction n with
  | zero =>
    obtain ⟨k, hk, he⟩ := next_rank (hq i m) 0
    exact ⟨k, hk, he.trans (Nat.count_zero _)⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    obtain ⟨l, hl, hlk⟩ := next_rank (hq i m) (k + 1)
    refine ⟨l, hl, hlk.trans ?_⟩
    change freeRank q i m (k + 1) = n + 1
    simp [freeRank_succ, hk, he]

/-- The inverse search terminates on legal conditions. -/
def freeSlot {q : Q} (hq : legal q) (i m n : ℕ) : ℕ :=
  Nat.find (freeRank_onto hq i m n)

theorem freeSlot_spec {q : Q} (hq : legal q) (i m n : ℕ) :
    q i (pair m (freeSlot hq i m n)) = none ∧
      freeRank q i m (freeSlot hq i m n) = n :=
  Nat.find_spec (freeRank_onto hq i m n)

theorem freeSlot_rank {q : Q} (hq : legal q) (i m k : ℕ) (hk : q i (pair m k) = none) :
    freeSlot hq i m (freeRank q i m k) = k := by
  have hs := freeSlot_spec hq i m (freeRank q i m k)
  exact Nat.count_injective (p := fun t => q i (pair m t) = none) hs.1 hk hs.2

def targetCol {q : Q} (hq : legal q) (i j : ℕ) : ℕ :=
  pair j.unpair.1 (freeSlot hq i j.unpair.1 j.unpair.2)

theorem targetCol_free {q : Q} (hq : legal q) (i j : ℕ) :
    q i (targetCol hq i j) = none :=
  (freeSlot_spec hq i _ _).1

theorem source_target {q : Q} (hq : legal q) (i j : ℕ) :
    sourceCol q i (targetCol hq i j) = j := by
  rw [targetCol, sourceCol_pair, (freeSlot_spec hq i _ _).2, Nat.pair_unpair]

theorem target_source {q : Q} (hq : legal q) (i j : ℕ) (hj : q i j = none) :
    targetCol hq i (sourceCol q i j) = j := by
  rw [← Nat.pair_unpair j] at hj ⊢
  rw [sourceCol_pair]
  simp only [targetCol, Nat.unpair_pair, freeSlot_rank hq _ _ _ hj]

theorem legal_overlay {q r : Q} (hq : legal q) (hr : legal r) : legal (overlay q r) := by
  intro i m
  have hleft : Function.LeftInverse (freeRank q i m) (freeSlot hq i m) :=
    fun n => (freeSlot_spec hq i m n).2
  refine ((hr i m).image hleft.injective.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  change r i (pair m n) = none at hn
  change overlay q r i (pair m (freeSlot hq i m n)) = none
  obtain ⟨hf, he⟩ := freeSlot_spec hq i m n
  simp [overlay, sourceCol_pair, hf, he, hn]

theorem fill_target {q : Q} (hq : legal q) (x : W) (i j : ℕ) :
    fill q x i (targetCol hq i j) = x i j := by
  simp [fill, targetCol_free, source_target]

theorem overlay_target {q : Q} (hq : legal q) (r : Q) (i j : ℕ) :
    overlay q r i (targetCol hq i j) = r i j := by
  simp [overlay, targetCol_free, source_target]

def unfill {q : Q} (hq : legal q) (z : W) : W := fun i j => z i (targetCol hq i j)

theorem unfill_fill {q : Q} (hq : legal q) (x : W) : unfill hq (fill q x) = x := by
  funext i j
  exact fill_target hq x i j

theorem fill_unfill {q : Q} (hq : legal q) {z : W} (hz : fits q z) :
    fill q (unfill hq z) = z := by
  funext i j
  cases h : q i j with
  | some b => simp [fill, h, hz i j b h]
  | none => simp [fill, unfill, h, target_source hq i j h]

theorem continuous_fill (q : Q) : Continuous (fill q) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases h : q i j with
  | some b =>
    simp only [fill, h, Option.getD_some]
    exact continuous_const
  | none =>
    simp only [fill, h, Option.getD_none]
    exact continuous_apply_apply _ _

theorem continuous_unfill {q : Q} (hq : legal q) : Continuous (unfill hq) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply_apply _ _

def freeHomeomorph {q : Q} (hq : legal q) : W ≃ₜ {z : W // fits q z} where
  toFun x := ⟨fill q x, fits_fill q x⟩
  invFun z := unfill hq z.val
  left_inv := unfill_fill hq
  right_inv z := Subtype.ext (fill_unfill hq z.property)
  continuous_toFun := (continuous_fill q).subtype_mk (fits_fill q)
  continuous_invFun := (continuous_unfill hq).comp continuous_subtype_val

theorem fits_overlay_iff {q r : Q} (hq : legal q) (z : W) :
    fits (overlay q r) z ↔ ∃ x : W, fits r x ∧ fill q x = z := by
  constructor
  · intro hz
    refine ⟨unfill hq z, ?_, fill_unfill hq (fun i j b h => hz i j b (overlay_extends q r i j b h))⟩
    intro i j b h
    exact hz i (targetCol hq i j) b ((overlay_target hq r i j).trans h)
  · rintro ⟨x, hx, rfl⟩ i j b h
    cases hqij : q i j with
    | none =>
      have he : r i (sourceCol q i j) = some b := by simpa [overlay, hqij] using h
      simpa [fill, hqij] using hx i _ b he
    | some a =>
      have he : a = b := by simpa [overlay, hqij] using h
      simp [fill, hqij, he]

theorem differences_fill {q : Q} (hq : legal q) (x y : W) (i : ℕ) :
    {j | fill q x i j ≠ fill q y i j} =
      (targetCol hq i) '' {j | x i j ≠ y i j} := by
  ext j
  constructor
  · intro hj
    change fill q x i j ≠ fill q y i j at hj
    cases h : q i j with
    | some b => simp [fill, h] at hj
    | none => exact ⟨sourceCol q i j, by simpa [fill, h] using hj, target_source hq i j h⟩
  · rintro ⟨k, hk, rfl⟩
    change fill q x i (targetCol hq i k) ≠ fill q y i (targetCol hq i k)
    rwa [fill_target, fill_target]

theorem F_fill_iff {q : Q} (hq : legal q) (x y : W) : F (fill q x) (fill q y) ↔ F x y := by
  have hs : {i | {j | fill q x i j ≠ fill q y i j}.Infinite} =
      {i | {j | x i j ≠ y i j}.Infinite} := by
    ext i
    have hl : Function.LeftInverse (sourceCol q i) (targetCol hq i) := source_target hq i
    simp only [Set.mem_ofPred_eq, differences_fill hq, Set.infinite_image_iff hl.injective.injOn]
  unfold F
  rw [hs]

/-! Exact coordinate formulas on the codes. For a position numbered n, the
count below its column position and all oracle reads only use indices ≤ n. -/

def sourceIndex (q : Q) (n : ℕ) : ℕ :=
  pair n.unpair.1 (sourceCol q n.unpair.1 n.unpair.2)

theorem sourceIndex_pair (q : Q) (i m k : ℕ) :
    sourceIndex q (pair i (pair m k)) = pair i (pair m (freeRank q i m k)) := by
  simp [sourceIndex, sourceCol_pair]

theorem sourceIndex_le (q : Q) (n : ℕ) : sourceIndex q n ≤ n := by
  rw [← Nat.pair_unpair n]
  generalize n.unpair.1 = i
  generalize n.unpair.2 = j
  rw [← Nat.pair_unpair j, sourceIndex_pair]
  have h (a : ℕ) : Monotone (pair a) := (show StrictMono (pair a) from
    fun _ _ hab => Nat.pair_lt_pair_right a hab).monotone
  exact h i (h _ (Nat.count_le _))

theorem cq_pair_zero (q : Q) (i j : ℕ) : cq q (pair i j) = 0 ↔ q i j = none := by
  cases h : q i j <;> simp [cq, h]

theorem cq_overlay (q r : Q) (n : ℕ) :
    cq (overlay q r) n = if cq q n = 0 then cq r (sourceIndex q n) else cq q n := by
  cases h : q n.unpair.1 n.unpair.2 <;> simp [cq, overlay, sourceIndex, h]

theorem cp_fill (q : Q) (x : W) (y : B) (n : ℕ) :
    cp (fill q x, y) n = pair
      (if cq q n = 0 then (cp (x, y) (sourceIndex q n)).unpair.1 else (cq q n).pred)
      (cp (x, y) n).unpair.2 := by
  cases h : q n.unpair.1 n.unpair.2 <;> simp [cq, cp, fill, sourceIndex, h, Nat.add_comm]

end IU923
