import IU11121RowsSequenceValues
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

def BelowCollection (V : ZFCModel.{0}) (A B F x : V.obj) :=
  V.mem x A ∧ ∀ y, V.mem y F → V.atPair B x y

def PickBelow (V : ZFCModel.{0}) (A B F x : V.obj) :=
  (∃ y, BelowCollection V A B F y) → BelowCollection V A B F x

def PickFormula (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s, φ.holds M.mem s ↔
    PickBelow M (s 1) (s 2) (s 3) (s 0)

theorem lower_code :
    UniversalCode (fun M s => PickBelow M (s 1) (s 2) (s 3) (s 0)) := by
  unfold PickBelow BelowCollection
  repeat' first | apply UniversalCode.atom | apply UniversalCode.entry |
    apply UniversalCode.both | apply UniversalCode.some | apply UniversalCode.every |
    apply UniversalCode.imp

def ChosenBound (V : ZFCModel.{0}) (φ : Formula) (C E A B F x : V.obj) :=
  CompactName V C A x ∧ ∀ p, V.mem p C →
    Interpret V E (push x (push A (push B (V.env F)))) (stableSentence φ) p

theorem chosenBoundD (V : ZFCModel.{0}) (φ : Formula) (C E A B F x : Nat) :
    V.D (fun z => ChosenBound V φ (z C) (z E) (z A) (z B) (z F) (z x)) :=
  (compactD V C A x).both (namesScaleD V φ C E B F A x)

theorem chosen_bound_iff [Countable V.obj] (P : Presentation O) (code : PickFormula φ) :
    ChosenBound V φ P.carrier P.edges A B F x ↔
      CompactName V P.carrier A x ∧ ∀ G (g : Generic O G),
        PickBelow (extension P g) (g.name A) (g.name B) (g.name F) (g.name x) := by
  let s := push x (push A (push B (V.env F)))
  apply and_congr_right
  intro _
  constructor
  · intro h G g
    obtain ⟨p,m⟩ := g.nonempty
    have sat := (always_iff P (g.valid _ m) s φ).mp (h _ ((P.valid _).mpr (g.valid _ m))) G g m
    exact (code _ (normalized P g) (g.name ∘ s)).mp sat
  intro h p m
  exact (always_iff P ((P.valid _).mp m) s φ).mpr fun G g _ =>
    (code _ (normalized P g) (g.name ∘ s)).mpr (h G g)

theorem choose_bound [Countable V.obj] (P : Presentation O)
    (top : ∀ G, Generic O G → V.empty ∈ G) (code : PickFormula φ) (A B F : V.obj) :
    ∃ x, ChosenBound V φ P.carrier P.edges A B F x := by
  let s := push A (push B (V.env F))
  obtain ⟨a,h⟩ := supply_name P V.empty lower_code s (by
    intro G g _
    by_cases ex : ∃ y, BelowCollection (extension P g) (g.name A) (g.name B) (g.name F) y
    · exact ⟨ex.choose,fun _ => ex.choose_spec⟩
    exact ⟨g.name A,fun h => (ex h).elim⟩)
  obtain ⟨x,k,eq⟩ := compact_name P A a
  refine ⟨x,(chosen_bound_iff P code).mpr ⟨k,?_⟩⟩
  intro G g ex
  have good := h G g (top G g) ex
  rw [eq G g good.1]
  exact good

end
end IU11121.Spectra.FreshRows
