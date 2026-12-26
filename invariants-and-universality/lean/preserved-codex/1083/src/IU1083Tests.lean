import IU1083Regular

/-! Exact smallness at every dyadic threshold and the actual decoder
used for the Cohen dense-open enumeration. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts Streams
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal
variable {M : Z} {n : ℕ}

def Below (M x k : Z) := ∃ L ∈ M, ∃ U ∈ M, Good M x L U ∧
  ∃ z ∈ M, z = nat 0 ∧ Tight M U z z k

theorem below_def (x k : Fin n) : Represented (fun M e => Below M (e x) (e k)) := by
  unfold Below
  apply Represented.some
  apply Represented.some
  apply both
  · apply good_def
  apply Represented.some
  apply both
  · apply zero_def
  · apply tight_def

theorem price_zero : price (nat 0) = 0 := by
  have e : view (nat 0) = ∅ := by
    ext x
    simp [view,nat]
  rw [price_eq,e,measure_empty]

theorem below : ∀ᶠ M in finiteZFC, ∀ a : Code, a.raw ∈ M → ∀ k : ℕ,
    Below M a.raw (nat k) ↔ Small M a (err k) := by
  filter_upwards [basic,near,regular] with M b t r a ha k
  constructor
  · rintro ⟨L,hL,U,hU,g,_,_,rfl,v⟩
    have u := (tight_iff b 0 k).mp v
    rw [price_zero,add_zero,Nat.cast_zero,zero_add] at u
    exact ⟨L,hL,U,hU,sound b a g,u⟩
  · intro h
    have p := (small_iff r ha _).mp h
    obtain ⟨m,hm⟩ := err_small (tsub_pos_of_lt p)
    obtain ⟨L,hL,U,hU,g,u⟩ := t a ha m
    have le : fairHaar a.denoteᶜ ≤ price L := by
      rw [price_eq]
      exact measure_mono (IU1083.Bracket.sound (sound b a g)).2
    have k' := u.trans (ENNReal.add_lt_add_left ENNReal.one_ne_top hm)
    have eq : 1 + (err k - fairHaar a.denote) = err k + fairHaar a.denoteᶜ := by
      calc
        _ = (fairHaar a.denote + fairHaar a.denoteᶜ) + (err k - fairHaar a.denote) := by
          rw [measure_add_measure_compl a.measurable,measure_univ]
        _ = _ := by rw [add_right_comm,add_tsub_cancel_of_le p.le]
    rw [eq] at k'
    refine ⟨L,hL,U,hU,g,_,natural b 0,rfl,(tight_iff b 0 k).mpr ?_⟩
    rw [price_zero,add_zero,Nat.cast_zero,zero_add]
    exact lt_of_not_ge fun h => k'.not_ge (add_le_add h le)

open Encodable

theorem decode_bit {i : ℕ} {c : Bool} (h : decode i = some c) : encode c = i := by
  by_cases e : 2 ≤ i
  · rw [decode_ge_two _ e] at h
    contradiction
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · rw [decode_zero,Option.some.injEq] at h
    rw [← h,encode_false]
  · rw [decode_one,Option.some.injEq] at h
    rw [← h,encode_true]

theorem decode_word (i : ℕ) (s : Word) (h : decode i = some s) : encode s = i := by
  induction i using Nat.strong_induction_on generalizing s with
  | h i ih =>
    cases i with
    | zero =>
      rw [decode_list_zero,Option.some.injEq] at h
      rw [← h,encode_list_nil]
    | succ i =>
      rw [decode_list_succ] at h
      cases h₁ : (decode i.unpair.1 : Option Bool) with
      | none => simp [h₁] at h; contradiction
      | some c =>
        cases h₂ : (decode i.unpair.2 : Option Word) with
        | none => simp [h₁,h₂] at h; contradiction
        | some t =>
          have e : c :: t = s := by simpa [h₁,h₂] using h
          rw [← e,encode_list_cons,decode_bit h₁,
            ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le i)) _ h₂,Nat.pair_unpair]

def Starts (M i w : Z) := i ∉ words ∨ Prefix M i w

theorem starts_def (i w : Fin n) : Represented (fun M e => Starts M (e i) (e w)) :=
  (word_def i).no.either (prefix_def i w)

theorem starts_iff (b : Basic M) (i : ℕ) (w : Word) :
    Starts M (nat i) (tag w) ↔ wordAt i <+: w := by
  cases d : (decode i : Option Word) with
  | none =>
    have hn : nat i ∉ words := by
      intro h
      obtain ⟨v,hv⟩ := mem_range.mp h
      rw [← nat_injective hv,encodek] at d
      contradiction
    simp [Starts,hn,wordAt,d]
  | some s =>
    rw [← decode_word i s d,wordAt_encode]
    exact (or_iff_right (not_not.mpr (tag_mem s))).trans (prefix_iff b _ _)

end IU1083.FO.Boundary
