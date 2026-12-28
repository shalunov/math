import IU11121RowsMove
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

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

def StageMove (V : ZFCModel.{0}) (φ : Formula) (C E a b u x Y q w : V.obj) :=
  CompactName V C a q ∧ Answers V φ C E u (V.ordered b (V.ordered x Y)) q w

theorem stageMoveD (V : ZFCModel.{0}) (φ : Formula) (C E a b u x Y q w : ℕ) :
    V.D (fun s => StageMove V φ (s C) (s E) (s a) (s b) (s u) (s x) (s Y) (s q) (s w)) := by
  have d : V.D (fun s => ∃ v z, v = V.ordered (s x) (s Y) ∧ z = V.ordered (s b) v ∧
      CompactName V (s C) (s a) (s q) ∧ Answers V φ (s C) (s E) (s u) z (s q) (s w)) := by
    repeat' first | apply compactD | apply answersD | apply D.orderedEq | apply D.some | apply D.both
  exact d.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem select_stage_move [Countable V.obj] (P : Presentation O) (hu : O.valid u)
    (code : AnswerCode (MoveAnswer R₁) φ) (Y : V.obj)
    (input : ∀ G (g : Generic O G), u ∈ G → g.mem (g.name x) (g.name a))
    (valid : ∀ G (g : Generic O G), ∃ Φ N, Calibrates (extension P g) κ
      (g.name a) (g.name b) Φ N) :
    ∃ q w, StageMove V φ P.carrier P.edges a b u x Y q w := by
  obtain ⟨q,w,ok⟩ := produce_answers P hu (X:=V.ordered b (V.ordered x Y)) code (by
    intro G g gu
    let M := extension P g
    obtain ⟨Φ,N,_,mem,rel⟩ := valid G g
    have m := (mem (g.name x)).mp (input _ g gu)
    by_cases h : ∃ r t, M.atPair (g.name b) r (g.name x) ∧
        R₁ M (filterObj P g) (check P g Y) (g.name x) r t
    · obtain ⟨r,t,k,l⟩ := h
      exact ⟨r,t,(move_answer_iff P g _ _).mpr ⟨k,fun _ => l⟩⟩
    exact ⟨g.name x,g.name x,(move_answer_iff P g _ _).mpr
      ⟨(rel _ _).mpr ⟨m,m,InternalTree.refl _ _⟩,fun t => (h t).elim⟩⟩)
  obtain ⟨r,comp,eval⟩ := compact_name P a q
  refine ⟨r,w,comp,(answers_iff P hu code).mpr ?_⟩
  intro G g gu
  have h := (answers_iff P hu code).mp ok _ g gu
  obtain ⟨_,_,_,mem,rel⟩ := valid G g
  have m := (rel _ _).mp ((move_answer_iff P g _ _).mp h).1
  rw [eval _ g ((mem _).mpr m.1)]
  exact h

theorem StageMove.read [Countable V.obj] (P : Presentation O) (hu : O.valid u)
    (code : AnswerCode (MoveAnswer R₁) φ)
    (move : StageMove V φ P.carrier P.edges a b u x Y q w)
    (g : Generic O G₀) (gu : u ∈ G₀) :
    ChoiceMove R₁ (extension P g) (filterObj P g) (check P g Y) (g.name b) (g.name x)
      (g.name q) (g.name w) :=
  (move_answer_iff P g _ _).mp ((answers_iff P hu code).mp move.2 _ g gu)

end
end IU11121.Spectra.FreshRows
