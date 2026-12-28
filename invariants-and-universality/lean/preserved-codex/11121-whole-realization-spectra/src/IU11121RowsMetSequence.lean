import IU11121RowsDenseSequence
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

def ThinSequence (V : ZFCModel.{0}) (e C X q : V.obj) :=
  ∃ B, V.Map B V.omega C ∧ ∀ n, V.mem n V.omega → ∃ D F,
    V.atPair X n D ∧ V.atPair B n F ∧ V.sub F D ∧ FiniteSet V F ∧ EdgeCover V e q F

theorem thinD (V : ZFCModel.{0}) (e C X q : Nat) :
    V.D (fun z => ThinSequence V (z e) (z C) (z X) (z q)) := by
  unfold ThinSequence FiniteSet EdgeCover
  repeat' first | apply liftgraph | apply D.atPair | apply D.equi | apply D.sub |
    apply D.imp | apply D.every | apply D.some | apply D.both | apply D.atom |
    apply liftatom | apply tOmega | apply tIndex

theorem FiniteDecisions.met (P : Presentation O) (dec : FiniteDecisions P)
    (g₀ : Generic O G₀) (gr : r ∈ G₀) (mx : V.Map X V.omega Y)
    (dense : ∀ n, V.mem n V.omega → DenseBelow O r (V.app X n)) :
    ∃ q ∈ G₀, Forcing.Refines O q r ∧ ∃ B, V.Map B V.omega (V.power P.carrier) ∧
      ∀ n, V.mem n V.omega → V.sub (V.app B n) (V.app X n) ∧ FiniteSet V (V.app B n) ∧
        PredenseBelow O q (V.app B n) := by
  obtain ⟨D,rd⟩ := V.cut P.carrier
    (push P.edges (push (V.power P.carrier) (push X (V.env r))))
    (fun z => V.atPair (z 1) (z 0) (z 4) ∧ ThinSequence V (z 1) (z 2) (z 3) (z 0))
    (by apply D.both;apply D.atPair;apply thinD)
  obtain ⟨q,gq,mq⟩ := meet_below (D:=D) g₀ gr (by
    intro p pr
    obtain ⟨Z,mz,ed⟩ := restrict_sequence P mx dense pr
    obtain ⟨q,B,l,mb,h⟩ := dec p pr.1 Z _ mz (fun n m => (ed n m).2)
    refine ⟨q,l,(rd _).mpr ⟨(P.valid _).mpr l.1,(P.edge _ _).mpr (l.trans pr),B,mb,?_⟩⟩
    intro n mn
    obtain ⟨sub,fin,pred⟩ := h n mn
    exact ⟨_,_,(mx.2 _ mn).2,(mb.2 _ mn).2,fun _ w => (ed _ mn).1 _ (sub _ w),
      fin,(edge_cover P).mpr pred⟩)
  obtain ⟨_,qr,B,mb,ev⟩ := (rd q).mp mq
  refine ⟨q,gq,(P.edge _ _).mp qr,B,mb,?_⟩
  intro n mn
  obtain ⟨D,F,u,v,sub,fin,cover⟩ := ev _ mn
  obtain rfl := map_at mx u
  obtain rfl := map_at mb v
  exact ⟨sub,fin,(edge_cover P).mp cover⟩

end
end IU11121.Spectra.FreshRows
