import IU11121RowsReadDigit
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

omit [Countable V.obj] in
theorem TrialIndex.rows (pack : TrialIndex V K L I b a A) (bc : BaseChange V W ι)
    (m : V.mem i I) : ∀ n, W.mem n W.omega → W.Map (W.app (ι (V.app A i)) n) (ι K) (ι L) := by
  obtain ⟨sb,sa,ma,_⟩ := pack
  have mm := (sa _).mp (ma.2 i m).1
  intro n mn
  obtain ⟨u,mu,rfl⟩ := bc.naturals mn
  rw [bc.app mm mu]
  exact bc.map ((sb _).mp (mm.2 u mu).1)

theorem StageFrame.digit (fr : StageFrame book gen mi W ι H₁)
    (gs : s ∈ G₀) (di : Dom V.toSets s i)
    (pack : TrialIndex V K L I b a A) (sq : V.Product V.omega V.omega K)
    (active : V.mem i I)
    (mz : W.Map X₃ (ι L) W.two)
    (hit : HasRun W H₁ (ι book.conditions) (ι K) (ι A) (ι s) (ι i) X₃) :
    ∃ p F, StageValue W H₁ (ι book.conditions) (ι i) (ι (V.app s i)) p ∧
      BoardAt W H₁ (ι book.conditions) (ι i) F ∧
      ∀ z, W.mem z F ↔ ReadDigit W p (ι (V.app A i)) X₃ z := by
  obtain ⟨U,t,u,F,x,m,ht,hx,val,bd,rec'⟩ := hit
  have bc := fr.outer
  have sp : Supported V J s := (gen.valid _ gs).1.1
  obtain ⟨j,y,sy,ej,rfl⟩ := bc.entry hx
  have e := bc.inject ej
  subst j
  obtain rfl := sp.eval sy
  obtain rfl := map_at (bc.map pack.2.2.1) ht
  rw [bc.app pack.2.2.1 active] at rec'
  have stage : StageValue W H₁ (ι book.conditions) (ι i) (ι (V.app s i)) u := ⟨U,m,val⟩
  have board : BoardAt W H₁ (ι book.conditions) (ι i) F := ⟨U,m,bd⟩
  refine ⟨u,F,stage,board,?_⟩
  obtain rfl := fr.read.mp stage
  let g := prefix_generic gen mi
  obtain ⟨u,v,uv⟩ := book.complete i mi
  have cal := book.correct i mi u v uv _ g
  have co := calibrated_generic gen mi cal
  have onG : g.name (V.app s i) ∈ CoordinateFilter D₀ G₀ i g :=
    ⟨s,gs,di,(D₀.stages i).reflexive _ g _ (coordinate_value gen mi g gs di)⟩
  obtain ⟨T,r,tr,_⟩ := co.valid _ onG
  have pc := ground_change (book.table.code i mi) g
  have pair := pc.prod sq
  rw [pc.omega] at pair
  have rows := pack.rows bc active
  rw [← fr.ground K] at rec' rows
  exact Recorded.digit (normalized _ _) cal.1 tr co fr.base (fr.on_board board) onG pair rec' mz rows

end
end IU11121.Spectra.FreshRows
