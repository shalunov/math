import IU11121RowsAlignedTail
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

theorem IterationRun.exact_coordinate (run : IterationRun D₀ book f)
    (mi : V.mem i J) (present : RunDomain V f i)
    (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀) :
    ∃ q, gen.mem q (gen.name (D₀.stages i).carrier) ∧
      ∀ z, gen.mem z q ↔ CellTail D₀ f i gen z := by
  obtain ⟨X,mf⟩ := run.1
  obtain ⟨α,start,step⟩ := run.2.2.2 i mi present
  obtain ⟨x,y,m⟩ := book.complete i mi
  let P := book.table.code i mi
  have sp (n : Iℕ V) : Supported V J (V.app f n.val) := (run.2.1 n).1.1
  obtain ⟨h,mh,ev⟩ := delayed_sequence mf α start
    (fun n => (run.2.1 n).2 i) sp
  obtain ⟨sc,car,_⟩ := book.correct i mi x y m _ gen
  obtain ⟨q,cq,tail⟩ := named_tail P gen (κ:=Forcing.kind V.toSets Z i)
    (car:=gen.name (D₀.stages i).carrier) sc mh (by
      intro a b ab
      obtain ⟨u,pu⟩ := prefix_exists V (V.app f (α+b).val) i
      rw [ev a,ev b]
      exact step x y m a b ab u pu _ gen (all _ _ pu))
  refine ⟨q,(car _).mpr cq,?_⟩
  intro z
  refine (tail z).trans ⟨?_,?_⟩
  · rintro ⟨k,hk⟩
    refine ⟨α+k,?_⟩
    intro a le
    obtain ⟨b,rfl⟩ := internal_gap ((le_add_of_nonneg_right (ProductSpace.N.nonneg k)).trans le)
    rw [← ev b]
    exact hk b (le_of_add_le_add_left le)
  rintro ⟨k,hk⟩
  refine ⟨k,?_⟩
  intro a le
  rw [ev a]
  exact hk _ (le.trans (le_add_of_nonneg_left (ProductSpace.N.nonneg α)))

def LastCell (V : ZFCModel.{0}) (G f i z : V.obj) :=
  ∃ k, V.mem k V.omega ∧ ∀ n, V.mem n V.omega → V.sub k n →
    ∃ p u t, V.atPair f n p ∧ V.atPair p i u ∧ Valued V G u t ∧ V.mem z t

def LastAnswer (V : ZFCModel.{0}) (G X q w : V.obj) :=
  ∀ f i t, X = V.ordered f i → V.mem t w →
    (∀ z, V.mem z t ↔ LastCell V G f i z) → q = t

theorem last_answer_code : ∃ φ, AnswerCode LastAnswer φ := by
  have c : UniversalCode (fun M s => LastAnswer M (s 3) (s 2) (s 1) (s 0)) := by
    unfold LastAnswer LastCell
    repeat' first | apply UniversalCode.valuedC | apply UniversalCode.subset |
      apply UniversalCode.entry | apply UniversalCode.eqT | apply UniversalCode.index |
      apply UniversalCode.opair | apply UniversalCode.every | apply UniversalCode.imp |
      apply UniversalCode.some | apply UniversalCode.both | apply UniversalCode.iff |
      apply UniversalCode.atom | apply UniversalCode.memT | apply UniversalCode.om
  exact c

end
end IU11121.Spectra.FreshRows
