import IU881TranslationTests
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

def lineLoss (a w b k : N M) (x : Real M) :=
  CutAdd M (squareChange M (realised d k 0 x) (linePrediction d a w b k 0 x))
    (squareChange M (realised d k 1 x) (linePrediction d a w b k 1 x))

theorem line_loss_code (a w b : N M) : RailBank M (lineLoss d a w b) := by
  intro Γ A i y u v
  have f (j : N M) : Num A (fun t => lineSymbol a w b (i t) (y t) j) :=
    Num.cond (carryAtD a w b u v) (Num.const _) (Num.const _)
  have g (j : N M) := square_change_V (digit_code d u (Num.const j) v)
    (digit_code d u (f j) (translateV a w b v))
  exact vCutOp false (g 0) (g 1)

theorem line_loss_rails (a k : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    CutRails M (lineLoss d a w b k) :=
  ((realised_unit d k 0).change (line_unit d a k 0 s t)).r.add
    ((realised_unit d k 1).change (line_unit d a k 1 s t)).r

theorem line_loss_bound (a k : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (x : Real M) :
    M.sub (lineLoss d a w b k x) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  have f (j : N M) := (realised_unit d k j).change (line_unit d a k j s t)
  rw [← cut_add_rational]
  exact cut_add_mono ((f 0).r.cut x) ((f 1).r.cut x) (cutOne_mem M) (cutOne_mem M) ((f 0).b x) ((f 1).b x)

theorem no_carry_late (a w b : N M) (x : Real M) (u : IU222FO.TailEq x (lineTranslate a w b x)) :
    ∃ l, ∀ k, l ≤ k → ¬ carryAt a w b k x := by
  obtain ⟨l,p⟩ := u
  refine ⟨l,fun k t v => ?_⟩
  have g := p k t
  rw [translate_bit,ite_eq_left v] at g
  rcases two_bits x k with e|e <;> simp [e,toggleBit,nz,Ne.symm nz] at g

theorem line_series (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1)
    (x : Real M) (h : M.mem x.v (translationCore d a w b)) :
    CutSummable M (fun k => lineLoss d a w b k x) := by
  obtain ⟨_,u,_,r⟩ := translation_comparison d a b s x h
  obtain ⟨l,p⟩ := no_carry_late a w b x u
  have y : wordTable M (NumberCuts M) (fun k => lineLoss d a w b k x) :=
    word_table (line_loss_code d a w b (Num.norm (V.root M)) (RV.const x))
      (fun k => (line_loss_rails d a k s t).cut x)
  apply eventual_sum_comparison y _ (fun k => line_loss_bound d a k s t x) r l (qOne M)
  intro k v
  have e : lineLoss d a w b k x = tapeDistance d x (lineTranslate a w b x) k := by
    simp only [lineLoss,linePrediction,lineSymbol,ite_eq_right (p k v),tapeDistance]
  rw [← e]
  exact (show M.sub (CutMul M (CutOne M) (lineLoss d a w b k x)) (lineLoss d a w b k x)
    from by rw [unitMul ((line_loss_rails d a k s t).cut x)]; exact subId _)

def lineLive (a w b : N M) :=
  TapeMeet M (translationCore d a w b) (TapeMeet M (liveTape d) (linePull a w b (liveTape d)))

theorem line_live_full (ad : AD M) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    fullEvent M d.μ (lineLive d a w b) := by
  have l : fullEvent M d.μ (liveTape d) := ⟨live_borel _ _ _,live_tape_full d⟩
  have v := line_pull_law d.m a s t l.1
  exact full_meet_event d.m (translation_full d ad a b s t)
    (full_meet_event d.m l ⟨v.1,v.2.trans l.2⟩)

theorem line_live_reductions (a : N M) (s : 0 < w) (x : Real M) (h : M.mem x.v (lineLive d a w b)) :
    TLe (observes d x) (observes d (lineTranslate a w b x)) ∧
    TLe (observes d (lineTranslate a w b x)) (observes d x) := by
  have c : Region M (fun z => ∃ i, live M d.G d.B i z) :=
    tape_ex (F:=live M d.G d.B) (fun u v => liveD' _ _ u v)
  rw [lineLive,tapeMeet_spec,tapeMeet_spec,line_pull_mem,liveTape,tapeSet_real c,tapeSet_real c] at h
  obtain ⟨v,⟨i,f⟩,j,g⟩ := h
  apply (degree_eq _ _).mp
  unfold observes
  rw [observation_degree d.e f,observation_degree d.e g]
  exact d.e.2.2.1 i j _ _ f g (translation_comparison d a b s x v).2.2.1

end IU881.Freeze
