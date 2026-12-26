import IU923Fair
import IU923Arith
import IU923Trees
import IU923Word
import IU491Counts

/-! Positive probability of a projected horizontal section is itself
a projection. Count passing input words, allowing any number of witnesses
for each such word. Both the section parameter and the bounding sequence
are read from a single existentially quantified real. -/

open InvariantsUniversality.RowPermutation
open InvariantsUniversality.JPCube.Effective
open scoped ENNReal

namespace IU923

namespace Mass

open Encodable (encode)

def digits (y : B) (n : ℕ) := List.ofFn fun j : Fin n => y j

def paired (k : ℕ) (u : List Bool) (w : List ℕ) : List ℕ :=
  (List.range k).map fun i => Nat.pair (fetch u i).toNat (fetch w i)

def test (t : PR) (k : ℕ) (u : List Bool) (w v : List ℕ) : ℕ :=
  run t (Nat.pair (encode (paired k u w)) (encode (v.take k)))

def passes (t : PR) (n : ℕ) (w d : List ℕ) (u : List Bool) : Prop :=
  u.length = n ∧ ∃ v : List ℕ, v.length = n ∧ (∀ i < n, fetch v i ≤ fetch d i) ∧
    ∀ k ≤ n, test t k u w v = 0

def enough (t : PR) (n k : ℕ) (w d : List ℕ) : Prop :=
  ∃ l : List (List Bool), l.Nodup ∧ 2 ^ n < l.length * k ∧ ∀ u ∈ l, passes t n w d u

theorem fetch_digits (y : B) {i n : ℕ} (hi : i < n) :
    fetch (digits y n) i = y i := by
  simp [fetch, digits, hi]

theorem take_digits (y : B) {k n : ℕ} (hk : k ≤ n) :
    (digits y n).take k = digits y k := by
  refine List.ext_getElem (by simp [digits, hk]) ?_
  intro i h h'
  simp [digits]

theorem paired_digits {n k : ℕ} (u : BitString n) (y : B) (hk : k ≤ n) :
    paired k (List.ofFn u) (digits y n) = digits (bitInput u y) k := by
  refine List.ext_getElem (by simp [paired, digits]) ?_
  intro i hi hi'
  have h : i < n := (show i < k by simpa [digits] using hi').trans_le hk
  simp only [paired, List.getElem_map, List.getElem_range, fetch_digits y h]
  simp [digits, fetch, bitInput, h]

theorem test_pass {n k : ℕ} {b : B} (t : PR) (u : BitString n) (y : B)
    (v : BoundString b n) (hk : k ≤ n) :
    test t k (List.ofFn u) (digits y n) (digits (pad v) n) =
      run t (Nat.pair (pre (bitInput u y) k) (pre (pad v) k)) := by
  rw [test, paired_digits u y hk, take_digits _ hk]
  rfl

theorem passes_iff (t : PR) (y b : B) (n : ℕ) (u : BitString n) :
    passes t n (digits y n) (digits b n) (List.ofFn u) ↔ u ∈ goodStrings t y b n := by
  simp only [passes, List.length_ofFn, true_and, goodStrings, Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro ⟨v, hv, hb, ht⟩
    let z : BoundString b n := fun i =>
      ⟨fetch v i, Nat.lt_succ_of_le ((hb i i.isLt).trans_eq (fetch_digits b i.isLt))⟩
    have he : digits (pad z) n = v := by
      refine List.ext_getElem (by simp [digits, hv]) ?_
      intro i hi hi'
      simp [digits, pad, z, fetch, hi']
    refine ⟨z, fun k => ?_⟩
    have hk := Nat.le_of_lt_succ k.isLt
    rw [← test_pass t u y z hk, he]
    exact ht _ hk
  · rintro ⟨v, hv⟩
    refine ⟨digits (pad v) n, by simp [digits], ?_, ?_⟩
    · intro i hi
      rw [fetch_digits _ hi, fetch_digits _ hi, pad, dite_eq_left hi]
      exact Nat.le_of_lt_succ (v _).isLt
    · intro k hk
      rw [test_pass t u y v hk]
      exact hv ⟨k, Nat.lt_succ_of_le hk⟩

theorem passes_mem (t : PR) (y b : B) (n : ℕ) (u : List Bool) :
    passes t n (digits y n) (digits b n) u ↔ u ∈ (goodStrings t y b n).image List.ofFn := by
  rw [Finset.mem_image]
  constructor
  · intro h
    have hn := h.1
    subst n
    refine ⟨u.get, (passes_iff _ _ _ _ _).mp ?_, List.ofFn_get u⟩
    rwa [List.ofFn_get]
  · rintro ⟨v, hv, rfl⟩
    exact (passes_iff _ _ _ _ _).mpr hv

theorem enough_iff (t : PR) (y b : B) (n k : ℕ) :
    enough t n k (digits y n) (digits b n) ↔ 2 ^ n < (goodStrings t y b n).card * k := by
  let s := (goodStrings t y b n).image List.ofFn
  have hcard : s.card = (goodStrings t y b n).card :=
    Finset.card_image_of_injective _ List.ofFn_injective
  rw [← hcard]
  constructor
  · rintro ⟨l, hl, hlt, h⟩
    have hsub : l.toFinset ⊆ s := fun u hu =>
      (passes_mem _ _ _ _ _).mp (h u (List.mem_toFinset.mp hu))
    have hm := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hl] at hm
    exact hlt.trans_le (Nat.mul_le_mul_right k hm)
  · intro hlt
    exact ⟨s.toList, s.nodup_toList, by rwa [Finset.length_toList],
      fun u hu => (passes_mem _ _ _ _ _).mpr (Finset.mem_toList.mp hu)⟩

theorem inv_lt_stage (t : PR) (y b : B) (n k : ℕ) :
    (k : ℝ≥0∞)⁻¹ < μ (stage t (fun x : IU923.W => cp (x, y)) b n) ↔
      enough t n k (digits y n) (digits b n) := by
  rw [enough_iff]
  cases k with
  | zero => simp
  | succ k => simpa [ENNReal.div_eq_inv_mul] using (lt_fair_stage_iff t y b n 1 k)

open Primrec in
theorem paired_primrec :
    Primrec (fun p : ℕ × List Bool × List ℕ => paired p.1 p.2.1 p.2.2) := by
  have hu : Primrec (fun z : (ℕ × List Bool × List ℕ) × ℕ => fetch z.1.2.1 z.2) :=
    option_getD.comp (list_getElem?.comp (fst.comp (snd.comp fst)) snd) (const default)
  have hw : Primrec (fun z : (ℕ × List Bool × List ℕ) × ℕ => fetch z.1.2.2 z.2) :=
    option_getD.comp (list_getElem?.comp (snd.comp (snd.comp fst)) snd) (const default)
  exact list_map (list_range.comp fst)
    (Primrec₂.natPair.comp ((dom_bool Bool.toNat).comp hu) hw).to₂

open Computable

variable {α : Type} [Primcodable α]

theorem test_comp (t : PR) {k : α → ℕ} {u : α → List Bool} {w v : α → List ℕ}
    (hk : Computable k) (hu : Computable u) (hw : Computable w) (hv : Computable v) :
    Computable (fun z => test t (k z) (u z) (w z) (v z)) := by
  have hpair := paired_primrec.to_comp.comp (hk.pair (hu.pair hw))
  have htake := Primrec.list_take.to_comp.comp hk hv
  exact (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp.comp
    (Primrec₂.natPair.to_comp.comp (Computable.encode.comp hpair) (Computable.encode.comp htake))

theorem passes_ar (t : PR) {n : α → ℕ} {w d : α → List ℕ} {u : α → List Bool}
    (hn : Computable n) (hw : Computable w) (hd : Computable d) (hu : Computable u) :
    Ar (fun _ z => passes t (n z) (w z) (d z) (u z)) := by
  unfold passes
  refine (Ar.eq (list_length.comp hu) hn).conj ?_
  apply Ar.ex
  refine (Ar.eq (list_length.comp snd) (hn.comp fst)).conj ?_
  apply Ar.conj
  · apply Ar.all
    exact (Ar.lt snd (hn.comp (fst.comp fst))).imp
      (Ar.le (fetch_comp.comp (snd.comp fst) snd) (fetch_comp.comp (hd.comp (fst.comp fst)) snd))
  · apply Ar.all
    exact (Ar.le snd (hn.comp (fst.comp fst))).imp
      (Ar.eq (test_comp t snd (hu.comp (fst.comp fst)) (hw.comp (fst.comp fst))
        (snd.comp fst)) (const 0))

theorem enough_ar (t : PR) {n k : α → ℕ} {w d : α → List ℕ}
    (hn : Computable n) (hk : Computable k) (hw : Computable w) (hd : Computable d) :
    Ar (fun _ z => enough t (n z) (k z) (w z) (d z)) := by
  unfold enough
  apply Ar.ex
  refine (Ar.nodup snd).conj ?_
  refine (Ar.lt (pow2.comp (hn.comp fst))
    (Primrec.nat_mul.to_comp.comp (list_length.comp snd) (hk.comp fst))).conj ?_
  apply Ar.all
  exact (Ar.mem snd (snd.comp fst)).imp
    (passes_ar t (hn.comp (fst.comp fst)) (hw.comp (fst.comp fst))
      (hd.comp (fst.comp fst)) snd)

theorem stage_ar (t : PR) {y b : RealVar → B} (hy : Fn y) (hb : Fn b) :
    Ar (fun r (_ : ℕ) => ∃ k, ∀ n, enough t n k (digits (y r) n) (digits (b r) n)) := by
  apply Ar.ex
  apply Ar.all
  have h : Fn (fun r (z : (ℕ × ℕ) × ℕ) =>
      (z.2, z.1.2, digits (y r) z.2, digits (b r) z.2)) :=
    (Fn.lift snd).pair ((Fn.lift (snd.comp fst)).pair
      (((word_fn hy).sub snd).pair ((word_fn hb).sub snd)))
  exact h.subst (enough_ar t fst (fst.comp snd) (fst.comp (snd.comp snd))
    (snd.comp (snd.comp snd)))

end Mass

open Mass

/-- The horizontal positivity test for the actual product of fair row laws.
One real codes both the target parameter y and the bounds b on all witnesses. -/
theorem proj_positive {P : W → Set B} (h : proj cp (fun p => p.2 ∈ P p.1)) :
    proj id (fun y => 0 < μ {x | y ∈ P x}) := by
  obtain ⟨t, ht⟩ := h
  refine (proj_of_ar (stage_ar t (tape_fn 0) (tape_fn 1)) (tape_fn 0)).congr fun y => ?_
  have e : {x | y ∈ P x} =
      {x | ∃ w, accepts t (fun z : W => cp (z, y)) x w} :=
    Set.ext fun x => ht (x, y)
  have hc : Continuous (fun x : W => cp (x, y)) :=
    continuous_cp.comp (continuous_id.prodMk continuous_const)
  rw [e, positive_projection_iff μ hc t]
  constructor
  · rintro ⟨r, ⟨k, hk⟩, rfl⟩
    exact ⟨k, tape 1 r, fun n => (inv_lt_stage t _ _ n k).mpr (hk n)⟩
  · rintro ⟨k, b, hk⟩
    obtain ⟨r, hr⟩ := tape_surj (fun i => if i = 0 then y else b)
    have hy : tape 0 r = y := hr 0
    have hb : tape 1 r = b := hr 1
    refine ⟨r, ⟨k, fun n => ?_⟩, hy⟩
    rw [hy, hb]
    exact (inv_lt_stage t y b n k).mp (hk n)

end IU923
