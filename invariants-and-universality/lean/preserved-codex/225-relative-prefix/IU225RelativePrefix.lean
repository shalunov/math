import IU823WordsFO

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.RelativePrefix
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

/-- Put a word coded by one internal numeral in front of the old tail. -/
def replacePrefix (w : N M) (t : Real M) :=
  tape (fun i => if i < lo w then look w i else bit t i)

theorem replacePrefix_computes (w : N M) {b t : Real M} (h : TLe t b) :
    TLe (replacePrefix w t) b := by
  let f : Fn M := fun i => if i < lo w then look w i else bit t i
  have hf : Computes (bit b) f :=
    Computes.ident.iflt (Computes.kon (lo w))
      ((Computes.kon w).look Computes.ident) h
  exact hf.bool.cong (fun i => (hf.1.bit_tape i).symm)

/-- A prefix can have nonstandard internal length; its code is still just
one permissible constant of the internal oracle calculus. -/
theorem replacePrefix_bits (n : N M) (r t : Real M) (i : N M) :
    bit (replacePrefix (tab n (bit r)) t) i =
      if i < n then bit r i else bit t i := by
  let w := tab n (bit r)
  let f : Fn M := fun j => if j < lo w then look w j else bit t j
  have hf : Inside f :=
    (Computes.ident.iflt (o := bit t) (Computes.kon (lo w))
      ((Computes.kon w).look Computes.ident) (Computes.self (bitIn t))).1
  change bit (tape f) i = _
  rw [hf.bit_tape]
  dsimp [f, w]
  rw [lo_tab]
  by_cases hi : i < n
  · simp only [ite_eq_left hi, look_tab (bitIn r) hi, bit_bool]
  · simp only [ite_eq_right hi, bit_bool]

/-- A finite internal alteration computes no more than the original tape. -/
theorem tle_of_tail (r t : Real M) (n : N M)
    (h : ∀ i, n ≤ i → bit r i = bit t i) : TLe r t := by
  have e : replacePrefix (tab n (bit r)) t = r := by
    apply Real.by_bit
    intro i
    rw [replacePrefix_bits]
    by_cases hi : i < n
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      exact (h i ((total n i).resolve_right hi)).symm
  rw [← e]
  exact replacePrefix_computes _ (Computes.self (bitIn t))

/-- For the actual join calculus the fixed relative upper cone is a
tail-invariant set of the free tape, with internally finite edits. -/
theorem relative_hit_tail_iff (b c r t : Real M) (n : N M)
    (h : ∀ i, n ≤ i → bit r i = bit t i) :
    TLe c (join b r) ↔ TLe c (join b t) := by
  have u := tle_of_tail r t n h
  have v := tle_of_tail t r n (fun i hi => (h i hi).symm)
  constructor
  · intro e
    exact e.trans (join_le (join_l b t) (u.trans (join_r b t)))
  · intro e
    exact e.trans (join_le (join_l b r) (v.trans (join_r b r)))

/-- Every genuine internal prefix of a tape has a continuation computable
in the base (in fact a zero-tailed continuation). -/
theorem low_in_each_prefix (b r : Real M) (n : N M) :
    ∃ t : Real M, TLe t b ∧ ∀ i, i < n → bit t i = bit r i := by
  let z : Real M := tape (fun _ => 0)
  have u : Computes (bit b) (fun _ => (0 : N M)) := Computes.kon 0
  have hz : TLe z b := u.bool.cong (fun i => (u.1.bit_tape i).symm)
  refine ⟨replacePrefix (tab n (bit r)) z, replacePrefix_computes _ hz, ?_⟩
  intro i hi
  rw [replacePrefix_bits,ite_eq_left hi]

/-- The fixed relative cone contains an internal cylinder exactly when
the target is already reducible to the base. This is not a nullity claim. -/
theorem contains_prefix_iff (b c : Real M) :
    (∃ (r : Real M) (n : N M), ∀ t : Real M,
       (∀ i, i < n → bit t i = bit r i) → TLe c (join b t)) ↔ TLe c b := by
  constructor
  · rintro ⟨r,n,H⟩
    obtain ⟨t,low,pre⟩ := low_in_each_prefix b r n
    exact (H t pre).trans (join_le (Computes.self (bitIn b)) low)
  · intro h
    exact ⟨b,0,fun t _ => h.trans (join_l b t)⟩

end IU225.RelativePrefix
