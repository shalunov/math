import IU11121RowsTagMatrix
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

variable {step : EmbeddedStep it G₀ gen i κ}
variable {T₀ : (extension step.stage step.pref).obj}

def StreamTags (step : EmbeddedStep it G₀ gen i κ) (L : V.obj) :=
  ∀ a, (extension step.stage step.pref).Map a (extension step.stage step.pref).omega
    (extension step.stage step.pref).two → ∃ z, V.mem z L ∧ gen.name z = step.before a

theorem ActiveTags.full [Countable V.obj] {book : ScaleBook it}
    (tags : ActiveTags it book φ B A i L) (gch : V.GCH)
    (mi : V.mem i V.omegaTwo) (cf : V.Cofinality V.omegaOne i)
    (alph : StemAlphabet V A) (code : AboveFormula φ)
    (lab : TagLabels V it.presentation.carrier B) (step : EmbeddedStep it G₀ gen i κ) :
    StreamTags step L := by
  intro a ma
  obtain ⟨K,z,mk,t,e⟩ := prefix_real_tag book gch gen mi cf step alph code lab ma
  exact ⟨_,(tags _).mpr ⟨K,mk,t⟩,e⟩

def StreamRestriction (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (H₁ : W.obj) :=
  ∃ H, ∀ a, V.Map a V.omega V.two → (V.mem a H ↔ W.mem (ι a) H₁)

theorem TagMatrix.restrict (mat : TagMatrix step X L T₀) (full : StreamTags step L)
    (pr : V.Product V.omega V.two X) (table : PrefixTable step (.mem 0 2) τ X L) :
    StreamRestriction (extension step.stage step.pref) (extension it.presentation gen)
      step.before (gen.name τ) := by
  let M := extension step.stage step.pref
  let j := check step.stage step.pref
  have bc := ground_change step.stage step.pref
  obtain ⟨R,r⟩ := table
  have mx := (pr _).mpr ⟨_,_,V.laws.infinity.1.1,(two_iff V.laws _).mpr (.inl rfl),rfl⟩
  let x := V.ordered V.empty V.empty
  have ok (z) (mz : V.mem z L) : M.atPair R (j z) (j x) ↔ gen.mem (gen.name z) (gen.name τ) :=
    r z x mz mx
  obtain ⟨H,h⟩ := M.cut (M.power (j X)) (push (j L) (push T₀ (push (j X) (push R (M.env (j x))))))
    (fun s => ∃ z, M.mem z (s 1) ∧ MatrixRow M (s 2) z (s 3) (s 0) ∧ M.atPair (s 4) z (s 5))
    (by repeat' first | apply matrixRowD | apply D.atom | apply D.some | apply D.both | apply liftatPair | apply tIndex)
  refine ⟨H,?_⟩
  intro a ma
  rw [h]
  constructor
  · rintro ⟨_,v,mv,row,m⟩
    obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp mv
    rw [(mat _ mz a ma).mp row]
    exact (ok z mz).mp m
  intro m
  obtain ⟨z,mz,e⟩ := full a ma
  rw [← e] at m
  exact ⟨(M.laws.power_spec _ _).mpr (stream_subset (bc.streamProduct pr) ma),
    j z,(bc.mem z L).mpr mz,(mat _ mz _ ma).mpr e.symm,(ok z mz).mpr m⟩

def StreamClosed (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (F : W.obj) :=
  ∀ a, V.Map a V.omega V.two → ∃ b, V.Map b V.omega V.two ∧ ι b = W.app F (ι a)

def OutputFormula (ψ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s,
    ψ.holds M.mem s ↔ ∃ y, M.atPair (s 2) (s 0) y ∧ M.mem (s 1) y

theorem output_formula : ∃ ψ, OutputFormula ψ := by
  change UniversalCode (fun M s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.mem (s 1) y)
  univBase11121

end
end IU11121.Spectra.FreshRows
