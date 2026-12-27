import IU881TranslationLaw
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

theorem carry_prefix (a b : N M) (s : 0 < w) {x z : Real M} (u : TapePrefix M k x z) :
    carryAt a w b k x ↔ carryAt a w b k z := by
  apply exists_congr
  intro i
  apply and_congr_right
  rintro rfl
  apply forall_congr'
  intro j
  by_cases t : j < i
  · rw [u _ (line_strict a s t)]
  simp [t]

theorem carry_test (a w b k : N M) : BTest M (carryAt a w b k) :=
  test_ex (J:=fun i x => k = lineSlot a w i ∧ carries a w b i x)
    (fun i v => ((Num.const _).eq (lineSlotV _ _ i)).and (carries_code _ _ _ i v))
    (fun i => (test_const M _).conj (carries_test a w b i))

def lineSymbol (a w b k : N M) (x : Real M) (j : N M) :=
  if carryAt a w b k x then toggleBit j else j

theorem symbol_valid (a w b k : N M) (x : Real M) {j : N M} (t : j = 0 ∨ j = 1) :
    lineSymbol a w b k x j = 0 ∨ lineSymbol a w b k x j = 1 := by
  unfold lineSymbol
  split
  · exact toggle_valid _
  exact t

theorem line_word (a b : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (k : N M) (x z : Real M) :
    InCyl z (Cyl x k) ↔ InCyl (lineTranslate a w b z) (Cyl (lineTranslate a w b x) k) := by
  constructor
  · intro v
    apply (own _ _).transfer
    rw [Cyl,lo_tab]
    exact translate_prefix a b s (agreeCyl v)
  intro v
  have g := translate_prefix a (toggleBit b) s
    (show TapePrefix M k (lineTranslate a w b x) (lineTranslate a w b z) from agreeCyl v)
  rw [translate_inverse a s t,translate_inverse a s t] at g
  exact (own _ _).transfer (by rw [Cyl,lo_tab]; exact g)

theorem line_child (a b : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (k : N M) (x z : Real M)
    {j : N M} (v : j = 0 ∨ j = 1) :
    InCyl z (extend (Cyl x k) j) ↔ InCyl (lineTranslate a w b z)
      (extend (Cyl (lineTranslate a w b x) k) (lineSymbol a w b k x j)) := by
  rw [next_word (n:=k) ⟨x,rfl⟩ z v,next_word (n:=k) ⟨lineTranslate a w b x,rfl⟩ _
    (symbol_valid a w b k x v),← line_word a b s t k x z]
  apply and_congr_right
  intro h
  have e : TapePrefix M k x z := agreeCyl h
  rw [lineSymbol,translate_bit,carry_prefix a b s e]
  split
  · exact ⟨congrArg toggleBit,fun y => (toggle_invol v).symm.trans
      ((congrArg toggleBit y).trans (toggle_invol (two_bits _ _)))⟩
  rfl

theorem line_pull_law (m : NativeFair M μ) (a : N M) (s : 0 < w)
    (t : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) :
    M.mem (linePull a w b E) (ActualBorel M) ∧ read M μ (linePull a w b E) = read M μ E := by
  obtain ⟨_,_,_,_,h⟩ := translate_law m a s t
  exact (h _ u).2

theorem translate_rails (m : NativeFair M μ) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1)
    (p : CutRails M P) : CutRails M (fun z => P (lineTranslate a w b z)) := by
  refine ⟨fun v => p.code (translateV a w b v),fun _ => p.cut _,fun q => ?_⟩
  have e := (line_pull_law m a s t (p.test q)).1
  rw [event_congr (P:=fun z => cutHas (P (lineTranslate a w b z)) q)
    (fun v => (V.const _).mem (p.code (translateV _ _ _ v))) e
    (fun x => by rw [line_pull_mem,tapeSet_real (p.has q).code])]
  exact e

theorem translate_integral (m : NativeFair M μ) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1)
    (c : CutRails M W) (f : M.mem F (ActualBorel M)) :
    railIntegral (fun z => W (lineTranslate a w b z)) μ (linePull a w b F) = railIntegral W μ F := by
  have u := translate_rails m a s t c
  have e := (line_pull_law m a s t f).1
  have y : railSum (fun z => W (lineTranslate a w b z)) μ (linePull a w b F) = railSum W μ F := by
    funext k
    apply accEq (railPartial u (fair_law m) e k) (railPartial c (fair_law m) f k) _ (pow k)
    intro i
    unfold railWeight
    apply congrArg (CutMul M _)
    rw [← (line_pull_law m a s t (rail_piece c f k i)).2]
    apply congrArg (read M μ)
    symm
    apply event_congr (P:=fun z => M.mem (lineTranslate a w b z).v (railPiece W F k i))
      (fun v => (translateV _ _ _ v).v.mem (V.const _)) (rail_piece u e k i)
    intro x
    simp only [railPiece,tapeMeet_spec,clopenDiff_spec,line_pull_mem,
      rail_upper_congr u c x (lineTranslate a w b x) rfl]
  rw [railIntegral,railIntegral,y]

end IU881.Freeze
