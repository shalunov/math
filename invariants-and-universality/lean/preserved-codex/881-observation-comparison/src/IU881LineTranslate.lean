import IU881CarryNull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def toggleBit (b : N M) := if b = 0 then (1 : N M) else 0

theorem toggle_valid (b : N M) : toggleBit b = 0 ∨ toggleBit b = 1 := by
  unfold toggleBit
  split <;> simp

theorem toggle_invol (t : b = 0 ∨ b = 1) : toggleBit (toggleBit b) = b := by
  rcases t with rfl|rfl <;> simp [toggleBit,nz]

theorem toggleV (u : Num A i) : Num A (fun t => toggleBit (i t)) :=
  Num.cond (u.eq (Num.const _)) (Num.const _) (Num.const _)

def carryAt (a w b j : N M) (x : Real M) :=
  ∃ k, j = lineSlot a w k ∧ carries a w b k x

theorem carryAtD (a w b : N M) (u : Num A i) (v : RV A y) :
    D A (fun t => carryAt a w b (i t) (y t)) := by
  apply D.exN
  have k := Num.norm (V.last A)
  exact (u.up.eq (lineSlotV a w k)).and (carries_code a w b k v.up)

def translatedBit (a w b : N M) (x : Real M) (i : N M) :=
  if carryAt a w b i x then toggleBit (bit x i) else bit x i

theorem translated_fn (a w b : N M) (v : RV A y) :
    FnV A (fun t => translatedBit a w b (y t)) := by
  have i := Num.norm (V.last A)
  exact Num.cond (carryAtD a w b i v.up) (toggleV (v.up.bit.call i)) (v.up.bit.call i)

/-- Addition of one (b=1), or subtraction of one (b=0), on the
least-significant-bit-first line a, a+w, a+2w, ... of the tape. -/
def lineTranslate (a w b : N M) (x : Real M) := tape (translatedBit a w b x)

theorem translateV (a w b : N M) (v : RV A y) :
    RV A (fun t => lineTranslate a w b (y t)) :=
  (translated_fn a w b v).tape

theorem translate_bit (a w b : N M) (x : Real M) (i : N M) :
    bit (lineTranslate a w b x) i =
      if carryAt a w b i x then toggleBit (bit x i) else bit x i := by
  have h : Inside (translatedBit a w b x) :=
    (translated_fn a w b (A:=base M) (RV.const x)).internal M.empty
  rw [lineTranslate,h.bit_tape,translatedBit]
  split
  · rcases toggle_valid (bit x i) with e|e <;> simp [e,IU823FO.bool,nz]
  exact bit_bool _ _

theorem carry_slot (a b k : N M) (s : 0 < w) (x : Real M) :
    carryAt a w b (lineSlot a w k) x ↔ carries a w b k x :=
  ⟨fun ⟨_,e,h⟩ => (line_unique a s e).symm ▸ h,fun t => ⟨k,rfl,t⟩⟩

theorem carry_other (a b i : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (x : Real M) :
    carries a w (toggleBit b) i (lineTranslate a w b x) ↔ carries a w b i x := by
  apply D.ind (r:=fun k => carries a w (toggleBit b) k (lineTranslate a w b x) ↔
    carries a w b k x) _ _ _ i
  · have k := Num.norm (V.root M)
    exact (carries_code _ _ _ k (RV.const _)).iff (carries_code _ _ _ k (RV.const _))
  · exact iff_of_true (fun i v => (lt0 i v).elim) (fun i v => (lt0 i v).elim)
  intro k h
  rw [carries_step,carries_step,h]
  apply and_congr_right
  intro v
  rw [translate_bit,ite_eq_left ((carry_slot a b k s x).mpr v)]
  exact ⟨fun g => (toggle_invol (two_bits x _)).symm.trans
    ((congrArg toggleBit g).trans (toggle_invol t)),congrArg toggleBit⟩

theorem translate_inverse (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (x : Real M) :
    lineTranslate a w (toggleBit b) (lineTranslate a w b x) = x := by
  apply Real.by_bit
  intro i
  have g : carryAt a w (toggleBit b) i (lineTranslate a w b x) ↔ carryAt a w b i x :=
    exists_congr (fun k => and_congr_right (fun _ => carry_other a b k s t x))
  rw [translate_bit,g,translate_bit]
  split
  · exact toggle_invol (two_bits _ _)
  rfl

theorem translate_prefix (a b : N M) (s : 0 < w) {x y : Real M} (u : TapePrefix M k x y) :
    TapePrefix M k (lineTranslate a w b x) (lineTranslate a w b y) := by
  intro j h
  have e : carryAt a w b j x ↔ carryAt a w b j y := by
    apply exists_congr
    intro i
    apply and_congr_right
    rintro rfl
    apply forall_congr'
    intro l
    by_cases r : l < i
    · rw [u _ (trans (line_strict a s r) h)]
    simp [r]
  rw [translate_bit,translate_bit,e,u _ h]

theorem translate_tail (a b : N M) (s : 0 < w) (x : Real M) (v : ¬ endlessCarry a w b x) :
    IU222FO.TailEq x (lineTranslate a w b x) := by
  obtain ⟨k,h⟩ := not_forall.mp v
  refine ⟨lineSlot a w k,fun i u => ?_⟩
  have g : ¬ carryAt a w b i x := by
    rintro ⟨j,rfl,c⟩
    rcases split_lt j k with l|l
    · exact ir _ (tll (line_strict a s l) u)
    exact h (fun i y => c i (tll y l))
  rw [translate_bit,ite_eq_right g]

end IU881.Freeze
