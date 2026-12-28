import IU11121RowsNamedHit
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def BranchDecision (V : ZFCModel.{0}) (A R q x τ : V.obj) :=
  ∀ i v, V.mem i V.omega → V.Map v i V.omega → V.sub v x →
    ∃ σ, Checked V A v σ ∧ stageAccept V R q σ τ

theorem dBranchDecision (V : ZFCModel.{0}) (A R q x τ : Nat) :
    V.D (fun z => BranchDecision V (z A) (z R) (z q) (z x) (z τ)) := by
  unfold BranchDecision
  repeat' first | apply dChecked | apply dAccept | apply D.sub | apply liftgraph |
    apply D.every | apply D.imp | apply D.some | apply D.both | apply liftatom | apply tIndex | apply tOmega

theorem branch_decision [Countable V.obj] (P : Presentation O) (vq : O.valid q) :
    BranchDecision V P.carrier P.edges q x τ ↔ ForcesBranch P q x τ := by
  constructor
  · intro dec G g mq i v mi mv vx
    have h := ground_change P g
    obtain ⟨j,mj,rfl⟩ := h.naturals mi
    rw [← h.omega] at mv
    obtain ⟨u,mu,rfl⟩ := h.finite_map (h.finite (finite_num V mj)) mv
    obtain ⟨σ,ck,acc⟩ := dec _ _ mj mu ((h.sub _ _).mp vx)
    rw [check_eq P g ck]
    exact (accepts_iff (P:=P) vq).mp acc G g mq
  intro force i v mi mv vx
  obtain ⟨σ,ck⟩ := labels_total V P.carrier v
  refine ⟨σ,ck,(accepts_iff (P:=P) vq).mpr ?_⟩
  intro G g mq
  have h := ground_change P g
  rw [← check_eq P g ck]
  have mv' := h.map mv
  rw [h.omega] at mv'
  exact force G g mq _ _ ((h.nat _).mpr mi) mv' ((h.sub _ _).mpr vx)

def HitDecision (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N A R τ d C J H q : V.obj) :=
  ∃ w x y U r, V.mem w H ∧ DigitWord V N V.omega x ∧ V.Map y V.omega V.two ∧
    JointCode V d C V.omega J x y w ∧ InternalTree.Tree V.toSets κ Φ N q U r ∧
    BranchDecision V A R q x τ ∧ ∀ s, V.mem s U → FitsOutput V side s x y

theorem dHitDecision (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (Φ N A R τ d C J H q : Nat) :
    V.D (fun z => HitDecision V κ side (z Φ) (z N) (z A) (z R) (z τ) (z d) (z C) (z J) (z H) (z q)) := by
  unfold HitDecision DigitWord JointCode CodesDigits
  repeat' first | apply dBranchDecision | apply dFitsOutput std | apply codeTree std |
    apply D.sub | apply liftgraph | apply D.every | apply D.imp | apply D.some | apply D.both |
    apply D.atom | apply liftatom | apply lifteq | apply tApp std | apply tOrdered |
    apply tIndex | apply tOmega | apply tTwo

end
end IU11121.Spectra.FreshRows
