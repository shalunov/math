import IU11121RowsActiveTags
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

variable {it : MeasuredIteration V Z V.omegaTwo}

variable {gen : Generic it.order G₀} {θ χ : Formula}

def PrefixTable (step : EmbeddedStep it G₀ gen i κ) (ψ : Formula) (τ X L : V.obj) :=
  ∃ T, ∀ z x, V.mem z L → V.mem x X →
    ((extension step.stage step.pref).atPair T (check step.stage step.pref z)
        (check step.stage step.pref x) ↔
      ψ.holds gen.mem (push (gen.name z) (push (check it.presentation gen x)
        ((extension it.presentation gen).env (gen.name τ)))))

theorem ActiveTags.table [Countable V.obj] {book : ScaleBook it}
    (tags : ActiveTags it book φ B A i L)
    (mi : V.mem i V.omegaTwo) (mf : V.Map f V.omegaTwo V.omegaTwo)
    (df : ∀ K, V.mem K V.omegaTwo → CoversAssertions it book φ ψ B A X τ K (V.app f K))
    (closed : ClosedMap V f i) (step : EmbeddedStep it G₀ gen i κ) :
    PrefixTable step ψ τ X L := by
  obtain ⟨H,inside⟩ := filter_inside step.stage step.pref
  obtain ⟨T,read⟩ := filter_table it.presentation ψ τ L X
    (ground_change step.stage step.pref) inside (fun _ m =>
      (initial_inclusion it mi (step.pref.valid _ m)).1)
  exact ⟨T,fun z x mz mx => (read z x mz mx).trans
    ((tags.bounded mi mf df closed mz mx).prefix gen mi).symm⟩

theorem reflection_club [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (gen : Generic it.order G₀) (alph : StemAlphabet V A) (sx : V.AtMost X V.omega)
    (B : V.obj) (φ ψ θ χ : Formula) (a b c : V.obj) :
    ∃ C, Forcing.Club V.toSets V.omegaTwo C ∧
      ∀ i, V.mem i C → ∀ (κ) (step : EmbeddedStep it G₀ gen i κ),
      ∃ L, ActiveTags it book φ B A i L ∧ PrefixTable step ψ a X L ∧
        PrefixTable step θ b X L ∧ PrefixTable step χ c X L := by
  obtain ⟨f,mf,df⟩ := decision_map book gch alph sx φ ψ B a
  obtain ⟨g,mg,dg⟩ := decision_map book gch alph sx φ θ B b
  obtain ⟨h,mh,dh⟩ := decision_map book gch alph sx φ χ B c
  obtain ⟨C,cC,read⟩ := triple_club mf mg mh
  refine ⟨C,cC,?_⟩
  intro i m κ step
  have mi := cC.1 _ m
  obtain ⟨u,v,w⟩ := read i m
  obtain ⟨L,t⟩ := active_tags book φ B A i
  exact ⟨L,t,t.table mi mf df u step,t.table mi mg dg v step,t.table mi mh dh w step⟩

end
end IU11121.Spectra.FreshRows
