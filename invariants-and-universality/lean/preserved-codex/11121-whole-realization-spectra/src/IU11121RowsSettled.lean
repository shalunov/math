import IU11121RowsTrialSystem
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

def Settled (V : ZFCModel.{0}) (G C I L h f i S : V.obj) :=
  ∃ y, TapeValue V G C f i y ∧ Pending V G C I L h f i S y ∧
    ∀ t, TapeValue V G C f i t → t = y

theorem settledD (std : StandardApp V) (G C I L h f i S : ℕ) :
    V.D (fun z => Settled V (z G) (z C) (z I) (z L) (z h) (z f) (z i) (z S)) := by
  have d : UniversalCode (fun M z => Settled M (z G) (z C) (z I) (z L) (z h) (z f) (z i) (z S)) := by
    unfold Settled
    repeat' first | apply UniversalCode.tapeValC | apply UniversalCode.pendingC |
      apply UniversalCode.equal | apply UniversalCode.both | apply UniversalCode.imp |
      apply UniversalCode.some | apply UniversalCode.every
  exact d.asD std

theorem settled_induction (std : StandardApp V)
    (step : ∀ i, V.mem i I → (∀ j, V.mem j I → V.mem j i → Settled V G C I L h f j S) →
      Settled V G C I L h f i S) :
    ∀ i, V.mem i I → Settled V G C I L h f i S := by
  obtain ⟨B,rd⟩ := V.cut I (push G (push C (push I (push L (push h (push f (V.env S)))))))
    (fun z => ¬Settled V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 7))
    (by apply D.neg; apply settledD std)
  change ∀ i, V.mem i B ↔ V.mem i I ∧ ¬ Settled V G C I L h f i S at rd
  intro i m
  by_contra no
  obtain ⟨j,mj,least⟩ := V.laws.foundation _ (nonempty_set ((rd _).mpr ⟨m,no⟩))
  obtain ⟨a,b⟩ := (rd _).mp mj
  exact b (step _ a (fun _ k l => Classical.byContradiction fun n =>
    least _ l ((rd _).mpr ⟨k,n⟩)))

variable [Countable V.obj] {gen : Generic D₀.order G₀}
theorem StageFrame.tape (fr : StageFrame book gen mi W ι H₁)
    (mf : V.Map f J B) (k : V.atPair f i (V.ordered q w)) :
    TapeValue W H₁ (ι book.conditions) (ι f) (ι i) y₁ ↔
      fr.lift ((prefix_generic gen mi).name w) = y₁ := by
  constructor
  · rintro ⟨a,t,e,l⟩
    have eq := (map_at (fr.outer.map mf) ((fr.outer.edge _ _ _).mpr k)).symm.trans
      (map_at (fr.outer.map mf) e)
    rw [fr.outer.ordered] at eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=W) eq
    exact fr.read.mp l
  intro m
  exact ⟨ι q,ι w,by rw [← fr.outer.ordered];exact (fr.outer.edge _ _ _).mpr k,fr.read.mpr m⟩

theorem StageFrame.pending (fr : StageFrame book gen mi W ι H₁)
    (sub : V.sub j i) {S w : (Before book gen mi).obj}
    (sz : ∀ z, (Before book gen mi).mem z S →
      (Before book gen mi).Map z (earlier book gen mi L) (Before book gen mi).two) :
    Pending W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) (fr.lift S) (fr.lift w) ↔
      Pending (Before book gen mi) (atStageFilter book gen mi) (earlier book gen mi book.conditions)
        (earlier book gen mi I) (earlier book gen mi L) (earlier book gen mi h)
        (earlier book gen mi f) (earlier book gen mi j) S w := by
  have bc : BaseChange V (Before book gen mi) (earlier book gen mi) := ground_change _ _
  have keep : ∀ u, (Before book gen mi).mem u (earlier book gen mi I) →
      (Before book gen mi).mem u (earlier book gen mi j) → Keeps (Before book gen mi) W fr.lift
        (atStageFilter book gen mi) H₁ (earlier book gen mi book.conditions) u := by
    intro u _ m
    obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp m
    exact fr.keeps (sub _ mv)
  have eq := fr.base.pending (w:=w) (h:=earlier book gen mi h) (f:=earlier book gen mi f)
    (normalized _ _) fr.standard keep sz
  simp only [fr.ground] at eq
  exact eq

end
end IU11121.Spectra.FreshRows
