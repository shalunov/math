import IU11121RowsStemRule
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

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

variable {test : V.obj → V.obj → Prop}

def SampledCell (V : ZFCModel.{0}) (test : V.obj → V.obj → Prop) (R T i x : V.obj) :=
  ∀ n : Iℕ V, ∃ l : Iℕ V, n ≤ l ∧ QueryAt V R (V.succ l.val) x ∧
    ∃ y, V.atPair T i (V.ordered l.val y) ∧ MatchesStems V test y

theorem exact_test (gen : Generic D₀.order G₀) (rule : StemRule D₀ book G₀ test)
    (sc : LayerSchedule D₀ book r X A U f) (re : Records D₀ book r X f g)
    (run : IterationRun D₀ book g)
    (fus : ExactFusion D₀ g s) (gs : s ∈ G₀)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ) (tr : TraceCode V φ J book.conditions book.edges A R U f K T)
    (mi : V.mem i J) (mk : V.mem i K) (di : Dom V.toSets s i)
    (z : (prefix_generic gen mi).Domain) :
    (prefix_generic gen mi).mem z ((prefix_generic gen mi).name (V.app s i)) ↔
      ∃ x, V.mem x C ∧ earlier book gen mi x = z ∧ SampledCell V test R T i x := by
  have seen : OnRun V g i (PrefixFilter D₀ G₀ i) := fun n _ pr =>
    prefix_in gen mi (gen.weaker _ gs _ (fus.below n)) pr
  have d := (fus.domain i).mp di
  obtain ⟨b,t⟩ := sc.trace clock req code re tr i mk d
  rw [fus.read gen gs mi di]
  constructor
  · intro h
    obtain ⟨x,mx,rfl⟩ := run.old_entry clock mi d (prefix_generic gen mi) seen h
    obtain ⟨k,m⟩ := h
    refine ⟨x,mx,rfl,?_⟩
    intro n
    obtain ⟨l,le,key⟩ := clock.after mx (max (max b k) n)
    obtain ⟨bk,nl⟩ := max_le_iff.mp le
    obtain ⟨bl,kl⟩ := max_le_iff.mp bk
    obtain ⟨p,y,gp,hp,a⟩ := (t l bl x key mi _ (prefix_generic gen mi) seen).mp (m l kl)
    exact ⟨l,nl,key,y,hp,rule.matching ((visible_all gen mi).prior gp) a⟩
  rintro ⟨x,_,rfl,h⟩
  apply run.tail_of_often mi d (prefix_generic gen mi) seen
  intro n
  obtain ⟨l,le,key,y,hit,mat⟩ := h (max n b)
  obtain ⟨nl,bl⟩ := max_le_iff.mp le
  obtain ⟨p,gp,m⟩ := rule.from_signal gen sc re fus gs code tr mi l.num hit mat
  exact ⟨l,nl,(t l bl x key mi _ (prefix_generic gen mi) seen).mpr ⟨p,y,gp,hit,m⟩⟩

end
end IU11121.Spectra.FreshRows
