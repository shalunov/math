import IU11121RowsMissedSet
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

def StageCover (V : ZFCModel.{0}) (G D k X H h μ q t : V.obj) :=
  ∃ Y B f ν r, StageValue V G D k X Y ∧ StageValue V G D k H B ∧
    StageValue V G D k h f ∧ StageValue V G D k μ ν ∧ StageValue V G D k q r ∧
    RosterCover V Y B f ν r t

namespace UniversalCode

macro "rosterCoverCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.stageValC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem rosterCoverC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => RosterCover M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold RosterCover FieldRule UnionOf
  rosterCoverCProof11121

macro "stageCoverCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.rosterCoverC | apply UniversalCode.stageValC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem stageCoverC (j0 j1 j2 j3 j4 j5 j6 j7 j8 : ℕ) :
    UniversalCode (fun M s => StageCover M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8)) := by
  unfold StageCover 
  stageCoverCProof11121


end UniversalCode

theorem StageFrame.cover (fr : StageFrame book gen mk W ι H₁) :
    StageCover W H₁ (ι book.conditions) (ι k) (ι X) (ι H) (ι h) (ι μ) (ι q) T₁ ↔
      RosterCover W (fr.lift ((prefix_generic gen mk).name X))
        (fr.lift ((prefix_generic gen mk).name H)) (fr.lift ((prefix_generic gen mk).name h))
        (fr.lift ((prefix_generic gen mk).name μ)) (fr.lift ((prefix_generic gen mk).name q)) T₁ := by
  unfold StageCover
  simp only [fr.read]
  constructor
  · rintro ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,m⟩
    exact m
  exact fun m => ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,m⟩

def ForcedCover (book : ScaleBook D₀) (p k X H h μ q τ : V.obj) :=
  ∀ G (gen : Generic D₀.order G), p ∈ G →
    StageCover (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions) (finalMap gen k)
      (finalMap gen X) (finalMap gen H) (finalMap gen h) (finalMap gen μ)
      (finalMap gen q) (gen.name τ)

omit [Countable V.obj] in
theorem force_cover (book : ScaleBook D₀) (gen : Generic D₀.order G₀)
    (val : StageCover (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen k) (finalMap gen X) (finalMap gen H) (finalMap gen h)
      (finalMap gen μ) (finalMap gen q) (gen.name τ)) :
    ∃ p ∈ G₀, ForcedCover book p k X H h μ q τ := by
  let P := D₀.presentation
  obtain ⟨a,ca⟩ := filter_label V P.carrier
  have v (G) (g : Generic D₀.order G) : g.name a = filterObj P g :=
    (ca.read P g).unique (filter_mem P g)
  obtain ⟨b,cb⟩ := labels_total V P.carrier book.conditions
  obtain ⟨c,cc⟩ := labels_total V P.carrier k
  obtain ⟨d,cd⟩ := labels_total V P.carrier X
  obtain ⟨e,ce⟩ := labels_total V P.carrier H
  obtain ⟨f,cf⟩ := labels_total V P.carrier h
  obtain ⟨u,cu⟩ := labels_total V P.carrier μ
  obtain ⟨w,cw⟩ := labels_total V P.carrier q
  let r := push a (push b (push c (push d (push e (push f (push u (push w (V.env τ))))))))
  obtain ⟨φ,t⟩ := UniversalCode.stageCoverC 0 1 2 3 4 5 6 7 8
  have spec (G) (g : Generic D₀.order G) : φ.holds g.mem (g.name ∘ r) ↔
      StageCover (FinalModel g) (finalFilter g) (finalMap g book.conditions) (finalMap g k)
        (finalMap g X) (finalMap g H) (finalMap g h) (finalMap g μ) (finalMap g q) (g.name τ) := by
    unfold finalFilter finalMap
    rw [← v G g,check_eq P g cb,check_eq P g cc,check_eq P g cd,check_eq P g ce,
      check_eq P g cf,check_eq P g cu,check_eq P g cw]
    exact t _ (normalized P g) _
  obtain ⟨p,gp,l⟩ := (gen.truth r φ).mp ((spec _ gen).mpr val)
  exact ⟨p,gp,fun _ g m => (spec _ g).mp ((g.truth r φ).mpr ⟨p,m,l⟩)⟩

end
end IU11121.Spectra.FreshRows
