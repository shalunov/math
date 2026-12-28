import IU11121RowsTraceSupport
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

structure CompiledBits (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (s h τ I B C R T Q : V.obj) : Prop where
  sub : V.sub I J
  small : V.AtMost I V.omega
  dom : ∀ i, Dom V.toSets s i ↔ V.mem i I
  trace : SmallTrace V I B T
  posts : SmallPosts V I B Q
  read : ∀ G (gen : Generic d.order G), s ∈ G →
    ∀ test, StemRule d book G test → ∀ n, V.mem n V.omega →
      (gen.mem (finalMap gen (V.app h n)) (gen.name τ) ↔ Posted V test Q n)
  run : ∃ r X U f g φ, LayerSchedule d book r X B U f ∧ Records d book r X f g ∧
    IterationRun d book g ∧ ExactFusion d g s ∧ CellClock V C R ∧
    CellRequirements d book R U ∧ AboveFormula φ ∧ TraceCode V φ J book.conditions book.edges B R U f I T

theorem compile_bits (book : ScaleBook D₀) (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (alph : StemAlphabet V B) (clock : CellClock V C R)
    (hr : D₀.order.valid r) (mh : V.Map h V.omega Y) (τ : V.obj) :
    ∃ s I T Q, Forcing.Refines D₀.order s r ∧ CompiledBits D₀ book s h τ I B C R T Q := by
  obtain ⟨X,mX,dec,dense⟩ := deciding_sets D₀.presentation r mh τ
  obtain ⟨U,req⟩ := cell_requirements book clock
  obtain ⟨f,sc⟩ := layer_sequence D₀ book alph req.1 next hr mX dense
  obtain ⟨g,mg,re⟩ := sc.1.sequence
  change Records D₀ book r X f g at re
  have run := re.run sc.1 mg
  obtain ⟨s,fus⟩ := exact_fusion run
  obtain ⟨I,sub,sm,sup⟩ := sc.1.support
  have dom := support_domain sc.1 sup re fus
  obtain ⟨φ,code⟩ := UniversalCode.aboveC 0 1
  change AboveFormula φ at code
  obtain ⟨T,st,tr⟩ := trace_support sc.1 φ R U alph.1 sup sm
  obtain ⟨Q,mQ,read⟩ := post_bits sc re mg fus (fun _ => (dom _).mp) mh mX dec code
  obtain ⟨_,_,_,_,_,e⟩ := re _ (0 : Iℕ V).num
  exact ⟨s,I,T,Q,(fus.below 0).trans e.root,sub,sm,dom,st,mQ,read,
    r,X,U,f,g,φ,sc,re,run,fus,clock,req,code,tr⟩

theorem CompiledBits.in_model (bits : CompiledBits D₀ book s h τ I B C R T Q)
    (gen : Generic D₀.order G₀) (gs : s ∈ G₀) (bc : BaseChange V W ι)
    (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁)
    (n : V.obj) (mn : V.mem n V.omega) :
    gen.mem (finalMap gen (V.app h n)) (gen.name τ) ↔
      Posted W (BoardStem W H₁ (ι book.conditions) (ι J)) (ι Q) (ι n) := by
  obtain ⟨_,mQ⟩ := bits.posts.1
  exact (bits.read _ gen gs _ (board_rule book gen bc std inside) n mn).trans
    (bc.posted _ mQ mn).symm

theorem CompiledBits.decode (bits : CompiledBits D₀ book s h τ I B C R T Q)
    (gen : Generic D₀.order G₀) (gs : s ∈ G₀)
    (ss : V.sub S I) (pack : TrialIndex V K L S b a A) (sq : V.Product V.omega V.omega K)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁)
    (mz : W.Map X₃ (ι L) W.two)
    (hits : SimultaneousRuns W H₁ (ι book.conditions) (ι K) (ι A) (ι S) (ι s) X₃) :
    BoardDecoding W H₁ (ι book.conditions) (ι J) (ι C) (ι R) (ι T) (ι A) (ι S) X₃ := by
  obtain ⟨r,X,U,f,g,φ,sc,re,run,fus,clock,req,code,tr⟩ := bits.run
  exact board_decoding gen sc re run fus gs clock req code tr ss
    (fun _ m => (bits.dom _).mpr (ss _ m)) pack sq bc std inside mz hits

end
end IU11121.Spectra.FreshRows
