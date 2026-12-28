import IU11121RowsTrialWindows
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

structure TrialWindows (V : ZFCModel.{0}) (J H C E A h S U : V.obj) : Prop where
  cell : ∀ i, V.mem i E → ∀ n, V.mem n V.omega → ∀ u, V.mem u C → ∀ a, V.mem a S →
    OnWindow V J H (fun z => CellWalk V u (V.app (V.app A i) n) a z)
  walk : ∀ i, V.mem i E → ∀ n, V.mem n V.omega → ∀ a, V.mem a S →
    OnWindow V J H (fun z => BitWalk V (V.app (V.app h i) z) (V.app (V.app A i) n) z a)
  dom : ∀ i, V.mem i E → ∀ a, V.mem a S →
    OnWindow V J H (fun z => Dom V.toSets (V.app (V.app h i) z) a)
  level : ∀ i, V.mem i E → ∀ n, V.mem n V.omega → ∀ j, V.mem j V.omega →
    OnWindow V J H (fun z => HasLevel V (V.app (V.app h i) z) (V.app (V.app A i) n) z j)
  reach : ∀ i, V.mem i E → ∀ n, V.mem n V.omega →
    OnWindow V J H (fun z => Reaches V (V.app (V.app h i) z) (V.app (V.app A i) n) z)
  skip : ∀ i, V.mem i E → ∀ n, V.mem n V.omega →
    OnWindow V J H (fun z => SkipsTrials V (V.app (V.app h i) z) (V.app A i) z n)
  digit : ∀ i, V.mem i E → ∀ n, V.mem n V.omega → ∀ a, V.mem a U →
    OnWindow V J H (fun z => HasDigit V (V.app (V.app h i) z) (V.app (V.app A i) n) z a)
  read : ∀ i, V.mem i E → ∀ a, V.mem a U →
    OnWindow V J H (fun z => ReadDigit V (V.app (V.app h i) z) (V.app A i) z a)

theorem TrialWindows.shield (std : StandardApp V) (law : Data V J X b c g μ)
    (t : WalkTests V K J X b C E A h S U) :
    Shield V X J b (fun H => TrialWindows V J H C E A h S U) := by
  have cell := shield4 (P:=fun i n u a z => CellWalk V u (V.app (V.app A i) n) a z)
    law.alg.1 t.active (V.refl_bound _) t.alphabet t.stems
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n u a, e 0 = (V.ordered i (V.ordered n (V.ordered u a))) ∧
      CellWalk V u (V.app (V.app (e 2) i) n) a (e 1)) (by solveRead11121 std))
    (fun i mi n mn u _ a _ => observe_cell_walk std law t.small (t.row i mi n mn) u a)
  have walk := shield3 (P:=fun i n a z => BitWalk V (V.app (V.app h i) z) (V.app (V.app A i) n) z a)
    law.alg.1 t.active (V.refl_bound _) t.stems
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n a, e 0 = (V.ordered i (V.ordered n a)) ∧
      BitWalk V (V.app (V.app (e 3) i) (e 1)) (V.app (V.app (e 2) i) n) (e 1) a) (by solveRead11121 std))
    (fun i mi n mn a _ => observe_walk std law t.small (t.deck i mi) (t.row i mi n mn) a)
  have dom := shield2 (P:=fun i a z => Dom V.toSets (V.app (V.app h i) z) a)
    law.alg.1 t.active t.stems
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i a, e 0 = (V.ordered i a) ∧
      Dom V.toSets (V.app (V.app (e 3) i) (e 1)) a) (by unfold Forcing.Dom;solveRead11121 std))
    (fun i mi a _ => observe_dom std law.probability.1 (t.deck i mi) a)
  have level := shield3 (P:=fun i n j z => HasLevel V (V.app (V.app h i) z) (V.app (V.app A i) n) z j)
    law.alg.1 t.active (V.refl_bound _) (V.refl_bound _)
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n j, e 0 = (V.ordered i (V.ordered n j)) ∧
      HasLevel V (V.app (V.app (e 3) i) (e 1)) (V.app (V.app (e 2) i) n) (e 1) j) (by unfold HasLevel Forcing.Dom;solveRead11121 std))
    (fun i mi n mn j _ => observe_has_level std law t.small (t.deck i mi) (t.row i mi n mn) j)
  have reach := shield2 (P:=fun i n z => Reaches V (V.app (V.app h i) z) (V.app (V.app A i) n) z)
    law.alg.1 t.active (V.refl_bound _)
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n, e 0 = (V.ordered i n) ∧
      Reaches V (V.app (V.app (e 3) i) (e 1)) (V.app (V.app (e 2) i) n) (e 1)) (by solveRead11121 std))
    (fun i mi n mn => observe_reaches std law t.small (t.deck i mi) (t.row i mi n mn))
  have skip := shield2 (P:=fun i n z => SkipsTrials V (V.app (V.app h i) z) (V.app A i) z n)
    law.alg.1 t.active (V.refl_bound _)
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n, e 0 = (V.ordered i n) ∧
      SkipsTrials V (V.app (V.app (e 3) i) (e 1)) (V.app (e 2) i) (e 1) n) (by unfold SkipsTrials;solveRead11121 std))
    (fun i mi n mn => observe_skips std law t.small (t.deck i mi) (t.row i mi) mn)
  have digit := shield3 (P:=fun i n a z => HasDigit V (V.app (V.app h i) z) (V.app (V.app A i) n) z a)
    law.alg.1 t.active (V.refl_bound _) t.digits
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i n a, e 0 = (V.ordered i (V.ordered n a)) ∧
      HasDigit V (V.app (V.app (e 3) i) (e 1)) (V.app (V.app (e 2) i) n) (e 1) a) (by unfold HasDigit Forcing.Dom;solveRead11121 std))
    (fun i mi n mn a _ => observe_has_digit std law t.small (t.deck i mi) (t.row i mi n mn) a)
  have read := shield2 (P:=fun i a z => ReadDigit V (V.app (V.app h i) z) (V.app A i) z a)
    law.alg.1 t.active t.digits
    (fun Y => V.relate Y X (push A (V.env h)) (fun e => ∃ i a, e 0 = (V.ordered i a) ∧
      ReadDigit V (V.app (V.app (e 3) i) (e 1)) (V.app (e 2) i) (e 1) a) (by solveRead11121 std))
    (fun i mi a _ => observe_digit std law t.small (t.deck i mi) (t.row i mi) a)
  exact (cell.and (walk.and (dom.and (level.and (reach.and (skip.and (digit.and read))))))).mono (fun _ _ r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2⟩)

end
end IU11121.Spectra.FreshRows
