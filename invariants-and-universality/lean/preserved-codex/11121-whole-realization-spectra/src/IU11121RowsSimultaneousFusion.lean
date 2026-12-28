import IU11121RowsScheduleFollows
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

def FiniteDecisions (P : Presentation O) :=
  ∀ r, O.valid r → ∀ X Y, V.Map X V.omega Y →
    (∀ n, V.mem n V.omega → DenseBelow O r (V.app X n)) →
    ∃ q B, Forcing.Refines O q r ∧ V.Map B V.omega (V.power P.carrier) ∧
      ∀ n, V.mem n V.omega → V.sub (V.app B n) (V.app X n) ∧ FiniteSet V (V.app B n) ∧
        PredenseBelow O q (V.app B n)

theorem simultaneous_fusion [Countable V.obj] (d : MeasuredIteration V Z J)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J) :
    FiniteDecisions d.presentation := by
  intro r hr X Y mx dense
  obtain ⟨book⟩ := calibration_table d
  obtain ⟨f,sc⟩ := scheduled_sequence d book next hr mx dense
  obtain ⟨g,mg,re⟩ := sc.sequence
  change Records d book r X f g at re
  obtain ⟨q,_,_,low⟩ := iteration_fusion (re.run sc mg)
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power d.presentation.carrier) (V.env f)
    (fun z => ∃ p F h a S, V.atPair (z 2) (z 0) (stageRecord V p F h a S (z 1)))
    (by repeat' first | apply recordPairD | apply D.some)
  obtain ⟨B,mb,read⟩ := select rr (by
    intro n mn
    obtain ⟨F,h,a,S,B,e⟩ := re n mn
    obtain ⟨D,m,sub,_⟩ := e.decisions
    obtain rfl := map_at mx m
    exact ⟨B,(V.laws.power_spec _ _).mpr (fun _ w => (d.presentation.valid _).mpr
      ((dense _ mn).1 _ (sub _ w)).1),_,_,_,_,_,e.entry⟩)
  obtain ⟨_,_,_,_,_,z⟩ := re _ (0 : Iℕ V).num
  refine ⟨q,B,(low 0).trans z.root,mb,?_⟩
  intro n mn
  obtain ⟨p,F,h,a,S,t⟩ := read n mn
  have e := sc.read t
  obtain ⟨D,m,sub,pred⟩ := e.decisions
  obtain rfl := map_at mx m
  obtain ⟨_,_,_,_,_,u⟩ := re n mn
  obtain rfl := (sc.unique t u.entry).1
  exact ⟨sub,e.finite,fun _ l => pred _ (l.trans (low ⟨n,mn⟩))⟩

end
end IU11121.Spectra.FreshRows
