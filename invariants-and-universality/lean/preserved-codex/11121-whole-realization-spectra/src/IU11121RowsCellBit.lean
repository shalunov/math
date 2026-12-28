import IU11121RowsCellClock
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

def BitTrue (V : ZFCModel.{0}) (C E x a u : V.obj) :=
  ∃ b, Checked V C x b ∧ stageAccept V E u b a

def BitFixed (V : ZFCModel.{0}) (C E x a u : V.obj) :=
  BitTrue V C E x a u ∨ ∀ v, V.atPair E v u → ¬ BitTrue V C E x a v

theorem bitTrueD (V : ZFCModel.{0}) (C E x a u : Nat) :
    V.D (fun z => BitTrue V (z C) (z E) (z x) (z a) (z u)) := by
  unfold BitTrue
  repeat' first | apply dChecked | apply dAccept | apply D.some | apply D.both

theorem bitFixedD (V : ZFCModel.{0}) (C E x a u : Nat) :
    V.D (fun z => BitFixed V (z C) (z E) (z x) (z a) (z u)) := by
  unfold BitFixed
  repeat' first | apply bitTrueD | apply D.either | apply D.atPair | apply D.every | apply D.neg | apply D.imp

theorem bit_true [Countable V.obj] (P : Presentation O) (hu : O.valid u) :
    BitTrue V P.carrier P.edges x a u ↔
      ∀ G (g : Generic O G), u ∈ G → g.mem (check P g x) (g.name a) := by
  constructor
  · rintro ⟨b,h,t⟩ G g ug
    rw [check_eq P g h]
    exact (accepts_iff P hu).mp t G g ug
  intro t
  obtain ⟨b,h⟩ := labels_total V P.carrier x
  refine ⟨b,h,(accepts_iff P hu).mpr ?_⟩
  intro G g ug
  rw [← check_eq P g h]
  exact t G g ug

theorem bit_decision (P : Presentation O) (hu : O.valid u) (x a : V.obj) :
    ∃ v, Forcing.Refines O v u ∧ BitFixed V P.carrier P.edges x a v := by
  by_cases yes : ∃ v, Forcing.Refines O v u ∧ BitTrue V P.carrier P.edges x a v
  · obtain ⟨v,l,t⟩ := yes
    exact ⟨v,l,.inl t⟩
  exact ⟨u,Forcing.self hu,.inr (fun v h t => yes ⟨v,(P.edge _ _).mp h,t⟩)⟩

theorem BitFixed.read [Countable V.obj] (dec : BitFixed V P.carrier P.edges x a u)
    (g : Generic O G₀) (ug : u ∈ G₀) (hu : O.valid u) :
    BitTrue V P.carrier P.edges x a u ↔ g.mem (check P g x) (g.name a) := by
  refine ⟨fun t => (bit_true P hu).mp t _ g ug,?_⟩
  intro m
  rcases dec with t|no
  · exact t
  obtain ⟨b,h⟩ := labels_total V P.carrier x
  rw [check_eq P g h] at m
  let e := push b (V.env a)
  obtain ⟨v,vg,force⟩ := (g.truth e (.mem 0 1)).mp m
  obtain ⟨w,_,wu,wv⟩ := g.directed _ ug _ vg
  apply False.elim
  apply no w ((P.edge _ _).mpr wu)
  refine ⟨b,h,(accepts_iff P wu.1).mpr ?_⟩
  intro G l wg
  exact (l.truth e (.mem 0 1)).mpr ⟨v,l.weaker _ wg _ wv,force⟩

end
end IU11121.Spectra.FreshRows
