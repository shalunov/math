import IUFixedMass
import IUFixedFraction

/-!
## Lower cuts of the conditional masses of countable unions

The distinguished fraction 0/1 belongs to every cut, including the cut
of the empty event.  This permits the branching rule to use a zero
contribution from one child. All other tests use strict comparison.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional.Mass

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

def zero : Frac := ⟨0, 1, by decide⟩

def Below (x : ℝ) (q : Frac) : Prop := q = zero ∨ q.val < x

theorem zero_val : zero.val = 0 := by simp [zero, Frac.val]

theorem frac_nonneg (q : Frac) : 0 ≤ q.val := by
  unfold Frac.val
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem exists_frac_btwn {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ q : Frac, x < q.val ∧ q.val < y := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp (h0.trans hr.le))
  let q : Frac := ⟨r.num.toNat, r.den, r.den_pos⟩
  have e : q.val = (r : ℝ) := by
    rw [Rat.cast_def]
    change (r.num.toNat : ℝ) / r.den = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  exact ⟨q, e.symm ▸ hr, e.symm ▸ hr'⟩

theorem neg_iff (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (q : Frac) :
    Below (1-x) q ↔ q = zero ∨ ∃ r : Frac, q.val + r.val < 1 ∧ ¬ Below x r := by
  constructor
  · rintro (hz | hq)
    · exact .inl hz
    have gap : x < 1 - q.val := by
      rcases h1.eq_or_lt with rfl | _
      · exact False.elim ((not_lt_of_ge (frac_nonneg q)) (by simpa using hq))
      · linarith only [hq]
    obtain ⟨r, hr, hs⟩ := exists_frac_btwn h0 gap
    refine .inr ⟨r, by linarith only [hs], ?_⟩
    rintro (rfl | hl)
    · rw [zero_val] at hr
      exact (not_lt_of_ge h0) hr
    · exact (not_lt_of_ge hr.le) hl
  · rintro (hz | ⟨r, hr, hs⟩)
    · exact .inl hz
    have hl : x ≤ r.val := le_of_not_gt (fun h => hs (.inr h))
    exact .inr (by linarith only [hr, hl])

/-- Any sound system containing the constituent cuts and closed under
strict binary averaging contains the entire cut of their countable union. -/
theorem completion (U : ℕ → Set Cantor) (hm : ∀ i, MeasurableSet (U i))
    (F : ∀ {n : ℕ}, (Fin n → Bool) → Frac → Prop)
    (sound : ∀ {n : ℕ} (s : Fin n → Bool) q, F s q → Below (probability (⋃ i, U i) s) q)
    (lower : ∀ i {n : ℕ} (s : Fin n → Bool) q, Below (probability (U i) s) q → F s q)
    (branch : ∀ {n : ℕ} (s : Fin n → Bool) (q r u : Frac),
      F (Fin.snoc s false) r → F (Fin.snoc s true) u → 2 * q.val < r.val + u.val → F s q)
    {n : ℕ} (s : Fin n → Bool) (q : Frac) :
    F s q ↔ Below (probability (⋃ i, U i) s) q := by
  let S {m : ℕ} (w : Fin m → Bool) : Set ℝ := {x | ∃ r, F w r ∧ r.val = x}
  let f {m : ℕ} (w : Fin m → Bool) := sSup (S w)
  have hz {m : ℕ} (w : Fin m → Bool) : F w zero := lower 0 w zero (.inl rfl)
  have hne {m : ℕ} (w : Fin m → Bool) : (S w).Nonempty := ⟨0, zero, hz w, zero_val⟩
  have hub {m : ℕ} (w : Fin m → Bool) : ∀ x ∈ S w, x ≤ 1 := by
    rintro x ⟨r, hr, rfl⟩
    rcases sound w r hr with rfl | he
    · rw [zero_val]
      exact zero_le_one
    · exact he.le.trans (le_one _ w)
  have val_le {m : ℕ} (w : Fin m → Bool) (r : Frac) (hr : F w r) : r.val ≤ f w :=
    le_csSup (s := S w) ⟨1, hub w⟩ ⟨r, hr, rfl⟩
  have h0 {m : ℕ} (w : Fin m → Bool) : 0 ≤ f w := zero_val.symm.le.trans (val_le w zero (hz w))
  have h1 {m : ℕ} (w : Fin m → Bool) : f w ≤ 1 := csSup_le (hne w) (hub w)
  have approximate {m : ℕ} (w : Fin m → Bool) (x : ℝ)
      (hin : ∀ r : Frac, r.val < x → F w r) : x ≤ f w := by
    apply le_of_not_gt
    intro h
    obtain ⟨r, hr, he⟩ := exists_frac_btwn (h0 w) h
    exact (not_lt_of_ge (val_le w r (hin r he))) hr
  have strict {m : ℕ} (w : Fin m → Bool) (a : Frac)
      (ha : a.val < (f (Fin.snoc w false) + f (Fin.snoc w true)) / 2) : F w a := by
    have left : 2 * a.val - f (Fin.snoc w true) < f (Fin.snoc w false) := by linarith only [ha]
    obtain ⟨_, ⟨r, hr, rfl⟩, hl⟩ := exists_lt_of_lt_csSup (hne (Fin.snoc w false)) left
    have right : 2 * a.val - r.val < f (Fin.snoc w true) := by linarith only [hl]
    obtain ⟨_, ⟨u, hu, rfl⟩, hh⟩ := exists_lt_of_lt_csSup (hne (Fin.snoc w true)) right
    exact branch w a r u hr hu (by linarith only [hh])
  have le {m : ℕ} (w : Fin m → Bool) : probability (⋃ i, U i) w ≤ f w :=
    dominate U hm f h0 h1
      (fun i {_} t => approximate t _ (fun r hr => lower i t r (.inr hr)))
      (fun {_} t => approximate t _ (strict t)) w
  refine ⟨sound s q, ?_⟩
  rintro (rfl | hq)
  · exact hz s
  · apply strict
    rw [split (MeasurableSet.iUnion hm)] at hq
    exact hq.trans_le (div_le_div_of_nonneg_right (add_le_add (le _) (le _)) (by norm_num))

end IU1082.Conventional.Mass
