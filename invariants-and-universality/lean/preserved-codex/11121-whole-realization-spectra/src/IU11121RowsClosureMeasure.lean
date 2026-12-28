import IU11121RowsClosureUpper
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

variable {Z' b' c' g' μ' : W.obj}

theorem BaseChange.closure_measure (h : BaseChange V W ι) (std : StandardApp W)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (cnt : V.AtMost J V.omega) (ms : V.mem S b) (cl : ProductClosed V Z c S) :
    ∃ A, W.mem A b' ∧ ProductClosed W Z' c' A ∧ ProductClosure W (ι J) Z' (ι S) A ∧
      W.app μ' A = ι (V.app μ S) := by
  obtain ⟨A,ma,ca,clos,lo⟩ := h.closure std P Q cnt ms
  refine ⟨A,ma,ca,clos,sub_eq (V:=W) ?_ lo⟩
  intro q mq
  obtain ⟨pq,u,mu,lt⟩ := (Q.cut ma).2.1 _ mq
  obtain ⟨v,pv,rfl⟩ := h.rational_down ((Q.cut ma).2.1 _ mu).1
  obtain ⟨a,d,_,pd,rfl⟩ := read_pos pv
  obtain ⟨x,wt⟩ := low_set a d
  have cuts : W.sub (ι x) (W.app μ' A) := by
    intro z mz
    obtain ⟨pz,l⟩ := (h.weight pd wt _).mp mz
    rw [frac,h.ordered] at mu
    exact (Q.cut ma).2.2 _ _ pz mu l
  have bound : V.sub x (V.app μ S) := by
    apply cl.upper P ms (weight_cut pd wt)
    intro K U fin nb
    obtain ⟨D,nd⟩ := neighborhood W Z' (ι S) (ι K)
    have fk : FiniteSubset W.toSets (ι K) (ι J) := ⟨(h.sub _ _).mpr fin.1,h.finite fin.2⟩
    have sz := h.bit_space P.alg.1 Q.alg.1 (P.sub ms)
    have md := (Q.led.1 _).mpr
      ⟨fun _ m => ((nd _).mp m).1,_,fk,(nd.control sz).2⟩
    have ad : W.sub A D := by
      intro w mw
      obtain ⟨m,near⟩ := (clos _).mp mw
      exact (nd.read Q.alg.1 sz fk.1 m).mpr (near _ fk)
    apply (h.sub _ _).mp
    rw [← h.neighborhood_measure P Q (P.sub ms) fin nb nd]
    exact join_sub (V:=W) cuts (Q.mono ma (Q.field md) ad)
  apply (h.sub _ _).mpr bound
  rw [frac,h.ordered] at lt
  exact (h.weight pd wt _).mpr ⟨pq,lt⟩

theorem BaseChange.closed_positive (h : BaseChange V W ι) (std : StandardApp W)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (cnt : V.AtMost J V.omega) (pos : IU11121.Positive V.toSets b μ S)
    (cl : ProductClosed V Z c S) :
    ∃ A, IU11121.Positive W.toSets b' μ' A ∧ ProductClosed W Z' c' A ∧
      ProductClosure W (ι J) Z' (ι S) A ∧ W.app μ' A = ι (V.app μ S) := by
  obtain ⟨A,ma,ca,clos,eq⟩ := h.closure_measure std P Q cnt pos.1 cl
  exact ⟨A,⟨ma,fun e => pos.2 (h.inject (eq.symm.trans (e.trans h.empty.symm)))⟩,ca,clos,eq⟩

end
end IU11121.Spectra.FreshRows
