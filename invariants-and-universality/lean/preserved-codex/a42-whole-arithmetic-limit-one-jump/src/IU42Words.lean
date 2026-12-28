/-
Universal binary descriptions. Represent a finite string by a natural
number w, with the leading marker in w+1. A word fits in b bits exactly
when w+1 < 2^(b+1). The interpreter field is read from the low end.
-/
import IU42Choice

set_option autoImplicit false
noncomputable section
namespace IUA42

def fits (w b : ℕ) : Prop := w+1 < 2^(b+1)

theorem fits_mono {w b d : ℕ} (hf : fits w b) (h : b ≤ d) : fits w d :=
  lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))

theorem fits_self (w : ℕ) : fits w w := Nat.lt_two_pow_self

def pack (c d : ℕ) : ℕ := 2^c * (2*d+1) - 1
def headCode (w : ℕ) := Nat.findGreatest (fun j => (w+1) % 2^j = 0) (w+1)
def dataCode (w : ℕ) := (w+1) / 2^(headCode w) / 2

theorem pack_succ (c d : ℕ) : pack c d + 1 = 2^c * (2*d+1) := by
  unfold pack
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))

theorem fits_pack {w b : ℕ} (c : ℕ) (h : fits w b) : fits (pack c w) (b+(c+1)) := by
  unfold fits at *
  rw [pack_succ,show b + (c+1) + 1 = c + (b+1+1) by omega,pow_add,pow_succ]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))

@[simp] theorem head_pack (c d : ℕ) : headCode (pack c d) = c := by
  unfold headCode
  rw [pack_succ]
  refine Nat.findGreatest_eq_iff.mpr ⟨?_,fun _ => Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),?_⟩
  · exact le_trans Nat.lt_two_pow_self.le (Nat.le_mul_of_pos_right _ (by omega))
  · intro n hn _ hmod
    have hd := dvd_trans (pow_dvd_pow (2 : ℕ) (show c+1 ≤ n from hn)) (Nat.dvd_of_mod_eq_zero hmod)
    rw [pow_succ] at hd
    exact Nat.not_two_dvd_bit1 d ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).mp hd)

@[simp] theorem data_pack (c d : ℕ) : dataCode (pack c d) = d := by
  rw [dataCode,head_pack,pack_succ,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  omega

theorem pow2_pr : Primrec fun n : ℕ => (2 : ℕ)^n :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) .id

theorem headCode_pr : Primrec headCode := by
  have hp : PrimrecRel (fun (w j : ℕ) => (w+1) % 2^j = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp .fst) (pow2_pr.comp .snd)) (.const 0)
  exact Primrec.nat_findGreatest .succ hp

theorem dataCode_pr : Primrec dataCode :=
  Primrec.nat_div.comp (Primrec.nat_div.comp .succ (pow2_pr.comp headCode_pr)) (.const 2)

/-- Compile the height into the finite program, as in U^Y(w,n,j,k). -/
def program (w n : ℕ) : ℕ := Nat.pair (headCode w) (Nat.pair (dataCode w) n)
@[simp] theorem program_pack (c d n) : program (pack c d) n = Nat.pair c (Nat.pair d n) := by
  simp [program]

theorem program_pr : Primrec₂ program :=
  (Primrec₂.natPair.comp (headCode_pr.comp .fst)
    (Primrec₂.natPair.comp (dataCode_pr.comp .fst) .snd)).to₂

/-- Supply even a completely arbitrary ordinary program to the universal
description language, ignoring the supplied height. -/
def plainTest (z : ℕ × ℕ × List ℕ) : Option ℕ := sim z.1.unpair.1 z.2.1 z.2.2
theorem plainTest_pr : Primrec plainTest :=
  sim_comp (Primrec.fst.comp (Primrec.unpair.comp .fst))
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)

theorem plain_correct {x y : Tape} {n p : ℕ} (h : Correct x y n p) :
    Correct x y n (program (pack (fixed plainTest_pr) p) n) := by
  rw [program_pack]
  intro j hj k
  have hk := h j hj k
  apply (fixed_ok plainTest_pr).answer
  · intro l v hv
    simp only [plainTest,Nat.unpair_pair] at hv
    exact Part.mem_unique ((sim_tracks y p _).sound hv) hk
  · simpa only [plainTest,Nat.unpair_pair] using (sim_iff y p _ _).mp hk

def Eligible (x y : Tape) (n b : ℕ) : Prop :=
  ∃ w, fits w b ∧ Correct x y n (program w n)

theorem Eligible.mono {x y : Tape} {n b d : ℕ} (h : Eligible x y n b) (hb : b ≤ d) :
    Eligible x y n d :=
  let ⟨w,hw,hc⟩ := h
  ⟨w,fits_mono hw hb,hc⟩

/-- A finite tuple is assembled for each n. This is induction in Prop,
not a computable choice of the tuple as n varies. -/
theorem finite_tower {x y : Tape} (h : ∀ j, Red (iter j x) y) (n : ℕ) :
    ∃ p, Correct x y n p := by
  have ht : ∃ z : Tape, Red z y ∧ ∀ j ≤ n, ∀ k, z (Nat.pair j k) = iter j x k := by
    induction n with
    | zero =>
      have hx := (readBit (h 0)).comp (Primrec.snd.comp .unpair).computableIn
      exact ⟨_,redBit hx,fun j hj k => by simp [Nat.eq_zero_of_le_zero hj]⟩
    | succ n ih =>
      obtain ⟨u,hu,hc⟩ := ih
      have hb := ((Primrec.eq.comp (Primrec.fst.comp .unpair) (.const (n+1))).decide).computableIn
        (O := bits y)
      have hv := (readBit (h (n+1))).comp (Primrec.snd.comp .unpair).computableIn
      refine ⟨_,redBit (hb.cond hv (readBit hu)),fun j hj k => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hlt|rfl
      · simp [Nat.ne_of_lt hlt,hc j (Nat.le_of_lt_succ hlt)]
      · simp
  obtain ⟨z,hz,hz'⟩ := ht
  obtain ⟨p,hp⟩ := (red_iff _ _).mp hz
  refine ⟨p,fun j hj k => ?_⟩
  rw [slot_succ,← hz' j hj k]
  exact hp _

theorem has_description {x y : Tape} (h : ∀ j, Red (iter j x) y) (n : ℕ) :
    ∃ b, Eligible x y n b :=
  let ⟨_p,hp⟩ := finite_tower h n
  ⟨_,_,fits_self _,plain_correct hp⟩

def menu (n a : ℕ) : List ℕ := (List.range (2^(a+1)-1)).map (fun w => program w n)

theorem menu_pr : Primrec₂ menu := by
  have hl : Primrec fun z : ℕ × ℕ => 2^(z.2+1)-1 :=
    Primrec.nat_sub.comp (pow2_pr.comp (Primrec.succ.comp .snd)) (.const 1)
  exact ((Primrec.list_range.comp hl).list_map
    (program_pr.comp .snd (Primrec.fst.comp .fst)).to₂).to₂

theorem menu_length (n a : ℕ) : (menu n a).length = 2^(a+1)-1 := by simp [menu]

theorem menu_correct (x y : Tape) (n a : ℕ) :
    Eligible x y n a ↔ ∃ p ∈ menu n a, Correct x y n p := by
  constructor
  · rintro ⟨w,hw,hp⟩
    unfold fits at hw
    exact ⟨_,List.mem_map.mpr ⟨w,List.mem_range.mpr (by omega),rfl⟩,hp⟩
  · rintro ⟨p,hp,hc⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    have hl := List.mem_range.mp hw
    exact ⟨w,by unfold fits; omega,hc⟩

theorem trace_of_lengths {x y : Tape} (hx : Red x y)
    {b : ℕ → ℕ} (hb : ComputableIn (bits y) b) (h : ∀ n, Eligible x y n (b n)) :
    Trace x y := by
  obtain ⟨f,hf,hc⟩ := finite_choice hx
  have hu := menu_pr.computableIn₂.comp Primrec.id.computableIn (lower (le_J y) hb)
  refine ⟨_,hf.comp (Primrec.id.computableIn.pair hu),?_⟩
  intro n j k hj
  have hs := hc n _ ((menu_correct x y n _).mp (h n)) j hj k
  rw [slot_succ] at hs
  exact Part.eq_some_iff.mpr hs

end IUA42
