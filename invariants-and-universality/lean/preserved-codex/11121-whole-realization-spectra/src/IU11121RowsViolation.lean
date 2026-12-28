import IU11121RowsCoverProgram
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

theorem missed_program (std : StandardApp V) (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (fr : StageFrame book gen mk (FinalModel gen) (finalMap gen) (finalFilter gen))
    (bad : ¬ CarriesFull (Before book gen mk) (FinalModel gen) fr.lift (Before book gen mk).omega) :
    ViolatingTable := by
  unfold CarriesFull at bad
  push Not at bad
  obtain ⟨X,b,c,f,μ,law,H,meet,X',b',c',f',μ',law',A,pos,miss⟩ := bad
  let M := Before book gen mk
  obtain ⟨h,mh,oh⟩ := field_roster law (M.refl_bound _)
  obtain ⟨q,mq,t,cover⟩ := fr.base.missed (normalized _ _) fr.standard law law' mh oh pos miss
  obtain ⟨τ,rfl⟩ := as_name gen t
  have pl : PrefixLaw M X H h μ q b c f := ⟨law,meet,mh,oh,mq⟩
  obtain ⟨X,rfl⟩ := as_name (prefix_generic gen mk) X
  obtain ⟨H,rfl⟩ := as_name (prefix_generic gen mk) H
  obtain ⟨h,rfl⟩ := as_name (prefix_generic gen mk) h
  obtain ⟨μ,rfl⟩ := as_name (prefix_generic gen mk) μ
  obtain ⟨q,rfl⟩ := as_name (prefix_generic gen mk) q
  obtain ⟨b,rfl⟩ := as_name (prefix_generic gen mk) b
  obtain ⟨c,rfl⟩ := as_name (prefix_generic gen mk) c
  obtain ⟨f,rfl⟩ := as_name (prefix_generic gen mk) f
  exact cover_program std next book gen mk pl (fr.cover.mpr cover)

end
end IU11121.Spectra.FreshRows
