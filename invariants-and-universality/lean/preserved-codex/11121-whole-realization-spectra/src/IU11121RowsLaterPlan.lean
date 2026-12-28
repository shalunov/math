import IU11121RowsTrialRow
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

def CanPlan (V : ZFCModel.{0}) (J L H f S : V.obj) :=
  ∀ (κ : Measured.Kind) Φ N p w, Scale V.toSets Φ N → InternalTree.Condition V.toSets κ Φ N p →
    InClosure V L S w → ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧
      InternalTree.Refines V.toSets q p ∧ PlanAt V J L H f S p w q

theorem later_plan (std : StandardApp V) (std' : StandardApp W) (bc : BaseChange V W ι)
    (law : Data V L Z b c g μ) (cnt : V.AtMost L V.omega)
    (cl : ProductClosed V Z c S) (ms : V.mem S b)
    (row : TrialRow V J L H f) (bd : SectionsBounded V L Z c μ H S) :
    CanPlan W (ι J) (ι L) (ι H) (ι f) (ι S) := by
  obtain ⟨X,_,_,_,_,Q⟩ := Data.for_bits W (ι L)
  obtain ⟨A,_,ca,read,_⟩ := bc.closure_measure std' law Q cnt ms cl
  have b' := bd.transfer bc std std' law Q (law.sub ms) read
  have r' := row.lift bc
  intro κ Φ N p w sc cp mw
  exact plan_at std' sc cp r'.pair Q r'.trials r'.sub r'.disjoint ca b' read mw

def Recorded (V : ZFCModel.{0}) (J f p z F : V.obj) :=
  ∃ T a, V.Map p T a ∧ FirstRun V J f p T z F

theorem Recorded.agree (hit : Recorded V J f p y F)
    (same : SameBits V H z y)
    (sub : ∀ n i, V.mem n V.omega → V.mem i J → V.mem (V.app (V.app f n) i) H) :
    Recorded V J f p z F := by
  obtain ⟨T,a,mp,rn⟩ := hit
  exact ⟨T,a,mp,rn.congr fun _ _ mn mi => same _ (sub _ _ mn mi)⟩

theorem TrialRow.realize (row : TrialRow V J L H f) (plan : PlanAt V J L H f S p w q)
    (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ref : InternalTree.Refines V.toSets q p)
    (sz : ∀ z, V.mem z S → V.Map z L V.two)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀) (mq : q ∈ G₀)
    (std' : StandardApp W) (bc : BaseChange V W ι)
    (mat : GenericMatrix V G₀ W ι F₁) :
    ∃ z, InClosure W (ι L) (ι S) z ∧ SameBits W (ι H) z (ι w) ∧
      Recorded W (ι J) (ι f) (ι p) z F₁ := by
  obtain ⟨_,mf⟩ := row.mapped
  exact plan.realize std sc cp ref row.pair mf row.trials row.sub sz gen mq std' bc mat

end
end IU11121.Spectra.FreshRows
