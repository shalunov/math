import IU11121RowsPlanRealize
import IU11121RowsPlanFormula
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

def InClosure (V : ZFCModel.{0}) (L S x : V.obj) :=
  V.Map x L V.two ∧ Adherent V L S x

def PlanAt (V : ZFCModel.{0}) (J L H f S p w q : V.obj) :=
  ∃ T a A, V.Map p T a ∧ (∀ x, V.mem x A ↔ InClosure V L S x) ∧ V.mem w A ∧
    RunPlan V J H f p T q w A

namespace UniversalCode
macro "adhereCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.planC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem adhereC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => Adherent M (s j0) (s j1) (s j2)) := by
  unfold Adherent FiniteSubset
  adhereCProof11121

macro "inClosureCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.adhereC | apply UniversalCode.planC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem inClosureC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => InClosure M (s j0) (s j1) (s j2)) := by
  unfold InClosure 
  inClosureCProof11121

macro "planAtCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.inClosureC | apply UniversalCode.adhereC | apply UniversalCode.planC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem planAtC (j0 j1 j2 j3 j4 j5 j6 j7 : ℕ) :
    UniversalCode (fun M s => PlanAt M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7)) := by
  unfold PlanAt 
  planAtCProof11121

end UniversalCode

theorem plan_at (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (ft : FreshTrials V J L f) (hl : V.sub H L)
    (apart : ∀ n i, V.mem n V.omega → V.mem i J → ¬ V.mem (V.app (V.app f n) i) H)
    (cl : ProductClosed V Z c A) (bd : SectionsBounded V L Z c μ H A)
    (read : ProductClosure V L Z S A) (mw : InClosure V L S w) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      PlanAt V J L H f S p w q := by
  obtain ⟨T,r,tr,nn,mass⟩ := cp
  have h (x) : V.mem x A ↔ InClosure V L S x :=
    (read _).trans (and_congr (law.alg.1 _) Iff.rfl)
  obtain ⟨q,cq,ref,plan⟩ := run_plan std sc tr nn mass sq law ft hl apart cl bd ((h _).mpr mw)
  obtain ⟨a,mp⟩ := tr.1
  exact ⟨q,cq,ref,T,a,A,mp,h,(h _).mpr mw,plan⟩

theorem PlanAt.realize (plan : PlanAt V J L H f S p w q)
    (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ref : InternalTree.Refines V.toSets q p)
    (sq : V.Product V.omega V.omega J) (mf : V.Map f V.omega B)
    (ft : FreshTrials V J L f) (hl : V.sub H L) (sz : ∀ z, V.mem z S → V.Map z L V.two)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀) (mq : q ∈ G₀)
    (std' : StandardApp W) (bc : BaseChange V W ι)
    (mat : GenericMatrix V G₀ W ι F₁) :
    ∃ z, InClosure W (ι L) (ι S) z ∧ SameBits W (ι H) z (ι w) ∧
      ∃ T a, W.Map (ι p) T a ∧ FirstRun W (ι J) (ι f) (ι p) T z F₁ := by
  obtain ⟨T,a,A,mp,h,mw,plan⟩ := plan
  obtain ⟨U,r,tr,nn,mass⟩ := cp
  obtain ⟨_,mu⟩ := tr.1
  have tu : T = U := V.laws.ext _ _ fun t =>
    ⟨fun m => (pair_domain mu (mp.2 _ m).2).1,fun m => (pair_domain mp (mu.2 _ m).2).1⟩
  subst U
  obtain ⟨Z,sp⟩ := V.map_space L V.two
  obtain ⟨Z',sp'⟩ := W.map_space (ι L) W.two
  have read : ProductClosure V L Z S A := fun x => (h _).trans (and_congr (sp _).symm Iff.rfl)
  obtain ⟨z,mz,near,ag,rn⟩ := plan.realize std sc tr ⟨T,r,tr,nn,mass⟩ ref sq sp mf ft hl
    (fun _ m => ((read _).mp m).1) mw gen mq std' bc mat sp'
  exact ⟨z,⟨(sp' _).mp mz,(read.trans sp (fun _ m => (sp _).mpr (sz _ m)) bc).mp near⟩,
    ag,_,_,bc.map mp,rn⟩

end
end IU11121.Spectra.FreshRows
