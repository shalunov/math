import IU11121RowsRegister
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization IU11122

def Lit (V : ZFCModel.{0}) (T y r : V.obj) := ∃ e, V.atPair T r e ∧ V.mem y e

def Panels (V : ZFCModel.{0}) (ω T Z H y : V.obj) :=
  ∀ r, V.mem r ω → V.mem r Z → (V.mem r H ↔ Lit V T y r)

theorem obs_panels (sig : Sigma V.toSets p d) (mt : V.Map T V.omega d) (Z H : V.obj) :
    Observed V p d (Panels V V.omega T Z H) := by
  let rel : GroundRelation V := fun s r y =>
    V.mem r (s 0) → (V.mem r (s 1) ↔ Lit V (s 2) y r)
  have dr : InternallyCodedRelation V rel := by
    intro idx r y
    unfold rel Lit
    sets16410
  apply obs_all sig (enumerate_nat V) dr (push Z (push H (V.env T)))
  intro i mi
  have hi : Observed V p d (fun y => Lit V T y i) :=
    ⟨_,(mt.2 _ mi).1,fun _ _ => ⟨fun m => ⟨_,(mt.2 _ mi).2,m⟩,fun ⟨_,e,m⟩ =>
      (map_at mt e).symm ▸ m⟩⟩
  apply obs_imp sig
  by_cases h : V.mem i H
  · exact obs_congr hi fun _ _ => (iff_true_left h).symm
  exact obs_congr (obs_not sig hi) (fun _ _ => (iff_false_left h).symm)

def Query (V : ZFCModel.{0}) (ω L A T n i m y : V.obj) :=
  ∃ Z, V.mem Z L ∧ ∃ H, V.mem H L ∧ Slot V A n i m Z H ∧ Panels V ω T Z H y

theorem obs_query (sig : Sigma V.toSets p d) (mt : V.Map T V.omega d)
    (en : Enumerated V L) (A n i m : V.obj) :
    Observed V p d (Query V V.omega L A T n i m) := by
  let rel : GroundRelation V := fun s Z y => ∃ H, V.mem H (s 0) ∧
    Slot V (s 1) (s 2) (s 3) (s 4) Z H ∧ Panels V (s 5) (s 6) Z H y
  have dr : InternallyCodedRelation V rel := by
    intro idx Z y
    unfold rel Slot Panels Lit
    sets16410
  apply obs_some sig en dr (push L (push A (push n (push i (push m (push V.omega (V.env T)))))))
  intro Z _
  let step : GroundRelation V := fun s H y =>
    Slot V (s 1) (s 2) (s 3) (s 4) (s 0) H ∧ Panels V (s 5) (s 6) (s 0) H y
  have ds : InternallyCodedRelation V step := by
    intro idx H y
    unfold step Slot Panels Lit
    sets16410
  apply obs_some sig en ds (push Z (push A (push n (push i (push m (push V.omega (V.env T)))))))
  intro H _
  exact obs_and sig (obs_const sig _) (obs_panels sig mt Z H)

theorem obs_formula (sig : Sigma V.toSets p d) (mt : V.Map T V.omega d)
    (en : Enumerated V L) (A n : V.obj) :
    Observed V p d (fun y => FormulaPass V L A n (Lit V T y)) := by
  let rel : GroundRelation V := fun s i y => ∃ m, V.mem m (s 0) ∧
    Query V (s 0) (s 1) (s 2) (s 3) (s 4) i m y
  have dr : InternallyCodedRelation V rel := by
    intro idx i y
    unfold rel Query Slot Panels Lit
    sets16410
  apply obs_all sig (enumerate_nat V) dr (push V.omega (push L (push A (push T (V.env n)))))
  intro i _
  let step : GroundRelation V := fun s m y => Query V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) m y
  have ds : InternallyCodedRelation V step := by
    intro idx m y
    unfold step Query Slot Panels Lit
    sets16410
  apply obs_some sig (enumerate_nat V) ds (push V.omega (push L (push A (push T (push n (V.env i))))))
  exact fun m _ => obs_query sig mt en A n i m

end
end IU11121.Spectra.FreshRows
