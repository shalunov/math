import IU11121RowsProductClosure
import IU11121RowsFiniteBack
import IU11121RowsFirstCardinal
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

theorem BaseChange.closure (h : BaseChange V W ι) (std : StandardApp W)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (cnt : V.AtMost J V.omega) (ms : V.mem S b) :
    ∃ A, W.mem A b' ∧ ProductClosed W Z' c' A ∧ ProductClosure W (ι J) Z' (ι S) A ∧
      W.sub (ι (V.app μ S)) (W.app μ' A) := by
  have ct := h.bound cnt
  rw [h.omega] at ct
  apply closure_bound std Q ct (h.bit_space P.alg.1 Q.alg.1 (P.sub ms)) (h.cut (P.cut ms))
  intro K U fin nb
  obtain ⟨k,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  have fk : FiniteSubset V.toSets k J := ⟨kj,h.reflect_finite fin.2⟩
  obtain ⟨D,d⟩ := neighborhood V Z S k
  have du : V.mem D c := (P.led.1 _).mpr
    ⟨fun _ m => ((d _).mp m).1,k,fk,(d.control (P.sub ms)).2⟩
  rw [h.neighborhood_measure P Q (P.sub ms) fk d nb,h.sub]
  exact P.mono ms (P.field du) (d.control (P.sub ms)).1

theorem BaseChange.adherent (h : BaseChange V W ι) (sp : Space V J Z)
    (sz : V.sub S Z) (mw : V.mem w Z) (near : Adherent V J S w) :
    Adherent W (ι J) (ι S) (ι w) := by
  intro K fin
  obtain ⟨k,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  obtain ⟨t,mt,eq⟩ := near k ⟨kj,h.reflect_finite fin.2⟩
  refine ⟨_,(h.mem _ _).mpr mt,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mj
  rw [h.app ((sp _).mp (sz _ mt)) (kj _ mi),h.app ((sp _).mp mw) (kj _ mi),eq _ mi]

theorem Adherent.chain (near : Adherent V J A w)
    (more : ∀ x, V.mem x A → Adherent V J S x) : Adherent V J S w := by
  intro K fin
  obtain ⟨t,mt,eq⟩ := near K fin
  obtain ⟨x,mx,e⟩ := more t mt K fin
  exact ⟨x,mx,fun _ m => (e _ m).trans (eq _ m)⟩

theorem ProductClosure.trans (cl : ProductClosure V J Z S A)
    (sp : Space V J Z) (sz : V.sub S Z) (h : BaseChange V W ι) :
    Adherent W (ι J) (ι A) x₁ ↔ Adherent W (ι J) (ι S) x₁ := by
  constructor
  · intro near
    apply near.chain
    intro t mt
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mt
    obtain ⟨mz,ad⟩ := (cl _).mp mx
    exact h.adherent sp sz mz ad
  intro near K fin
  obtain ⟨t,mt,eq⟩ := near _ fin
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mt
  exact ⟨_,(h.mem _ _).mpr ((cl _).mpr ⟨sz _ mx,fun _ _ => ⟨x,mx,fun _ _ => rfl⟩⟩),eq⟩

end
end IU11121.Spectra.FreshRows
