import IU11121RowsBoardDecoding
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

def DecidingSets (V : ZFCModel.{0}) (c e p h τ X : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app X n) ↔
    V.atPair e w p ∧ BitFixed V c e (V.app h n) τ w

theorem deciding_sets (P : Presentation O) (p : V.obj)
    (mh : V.Map h V.omega Y) (τ : V.obj) :
    ∃ X, V.Map X V.omega (V.power P.carrier) ∧ DecidingSets V P.carrier P.edges p h τ X ∧
      ∀ n, V.mem n V.omega → DenseBelow O p (V.app X n) := by
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power P.carrier)
    (push P.carrier (push P.edges (push p (push h (V.env τ)))))
    (fun z => ∃ x, V.atPair (z 5) (z 0) x ∧ ∀ w, V.mem w (z 1) ↔
      V.atPair (z 3) w (z 4) ∧ BitFixed V (z 2) (z 3) x (z 6) w)
    (by repeat' first | apply bitFixedD | apply D.iff | apply D.atPair | apply D.atom | apply D.every | apply D.some | apply D.both)
  obtain ⟨X,mX,ev⟩ := select rr (by
    intro n mn
    obtain ⟨S,r⟩ := V.cut P.carrier
      (push P.carrier (push P.edges (push p (push (V.app h n) (V.env τ)))))
      (fun z => V.atPair (z 2) (z 0) (z 3) ∧ BitFixed V (z 1) (z 2) (z 4) (z 5) (z 0))
      (by repeat' first | apply bitFixedD | apply D.atPair | apply D.both)
    refine ⟨S,(V.laws.power_spec _ _).mpr (fun _ m => ((r _).mp m).1),_,
      (mh.2 _ mn).2,fun w => (r _).trans (and_iff_right_of_imp ?_)⟩
    exact fun m => (P.valid _).mpr ((P.edge _ _).mp m.1).1)
  have d : DecidingSets V P.carrier P.edges p h τ X := by
    intro n mn
    obtain ⟨x,e,t⟩ := ev n mn
    obtain rfl := map_at mh e
    exact t
  refine ⟨X,mX,d,?_⟩
  intro n mn
  refine ⟨fun _ m => (P.edge _ _).mp ((d _ mn _).mp m).1,?_⟩
  intro q qp
  obtain ⟨w,wq,bit⟩ := bit_decision P qp.1 (V.app h n) τ
  exact ⟨w,(d _ mn _).mpr ⟨(P.edge _ _).mpr (wq.trans qp),bit⟩,wq⟩

def PostSet (V : ZFCModel.{0}) (φ : Formula) : GroundRelation V :=
  fun σ n H => ∃ D p x F L Y, V.atPair (σ 0) n D ∧ V.atPair (σ 1) n p ∧ V.atPair (σ 2) n x ∧
    V.sub F (σ 3) ∧ FiniteSet V F ∧ Patterns V (σ 4) F D L Y ∧ ReadCodeFor V φ (σ 5) (σ 6) (σ 7) (σ 8) p L Y ∧
    ∀ y, V.mem y H ↔ V.mem y L ∧ ∃ w, V.atPair Y y w ∧ BitTrue V (σ 9) (σ 8) x (σ 10) w

theorem postSetD (V : ZFCModel.{0}) (φ : Formula) :
    InternallyCodedRelation V (PostSet V φ) := by
  intro idx n H
  unfold PostSet FiniteSet
  repeat' first | apply bitTrueD | apply patternsD | apply readForD | apply D.atPair |
    apply D.atom | apply D.sub | apply D.equi | apply liftatom | apply tIndex | apply tOmega | apply D.iff | apply D.every | apply D.both | apply D.some

end
end IU11121.Spectra.FreshRows
