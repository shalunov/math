import IU11121RowsRecordedLift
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

def AtFilter (V : ZFCModel.{0}) (G C i U : V.obj) :=
  ∃ A, V.atPair C i A ∧ ∀ p, V.mem p U ↔ V.mem p G ∧ V.mem p A

def Board (V : ZFCModel.{0}) (G U i F : V.obj) :=
  (∃ A, V.Map F V.omega A) ∧ ∀ k, V.mem k V.omega →
    ∃ p x q y, V.mem p G ∧ V.atPair p i x ∧ Valued V U x q ∧ RootValue V q k y ∧ V.atPair F k y

namespace UniversalCode
macro "atFilterCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.valuedC | apply UniversalCode.firstRunC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem atFilterC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => AtFilter M (s j0) (s j1) (s j2) (s j3)) := by
  unfold AtFilter 
  atFilterCProof11121

macro "rootValCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.firstRunC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem rootValC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => RootValue M (s j0) (s j1) (s j2)) := by
  unfold RootValue LeastNode
  rootValCProof11121

macro "boardCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.rootValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.firstRunC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem boardC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => Board M (s j0) (s j1) (s j2) (s j3)) := by
  unfold Board 
  boardCProof11121

macro "recordedCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.boardC | apply UniversalCode.rootValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.firstRunC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem recordedC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => Recorded M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold Recorded 
  recordedCProof11121

end UniversalCode

theorem RootValue.up (rv : RootValue V q k y) (bc : BaseChange V W ι) :
    RootValue W (ι q) (ι k) (ι y) := by
  obtain ⟨r,⟨⟨v,e⟩,min⟩,ry⟩ := rv
  refine ⟨ι r,⟨⟨ι v,(bc.edge _ _ _).mpr e⟩,?_⟩,(bc.edge _ _ _).mpr ry⟩
  intro s u k
  obtain ⟨t,z,l,rfl,rfl⟩ := bc.entry k
  exact (bc.sub _ _).mpr (min _ _ l)

theorem Board.up (board : Board V G U i F) (bc : BaseChange V W ι) (sub : W.sub (ι G) H₁) :
    Board W H₁ (ι U) (ι i) (ι F) := by
  obtain ⟨⟨A,ma⟩,read⟩ := board
  refine ⟨⟨ι A,by rw [← bc.omega];exact bc.map ma⟩,?_⟩
  intro k mk
  obtain ⟨j,mj,rfl⟩ := bc.naturals mk
  obtain ⟨p,x,q,y,m,e,l,r,v⟩ := read j mj
  exact ⟨_,_,_,_,sub _ ((bc.mem _ _).mpr m),(bc.edge _ _ _).mpr e,l.lift bc,r.up bc,
    (bc.edge _ _ _).mpr v⟩


end
end IU11121.Spectra.FreshRows
