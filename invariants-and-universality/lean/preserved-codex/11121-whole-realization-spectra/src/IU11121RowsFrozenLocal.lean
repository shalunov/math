import IU11121RowsClamp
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

theorem control_apps (sp : Space V J Z) (sub : V.sub K J)
    (ctl : Controls V Z A K) (mx : V.mem x Z) (my : V.mem y Z)
    (eq : ∀ i, V.mem i K → V.app x i = V.app y i) : V.mem x A ↔ V.mem y A := by
  have xm := (sp _).mp mx
  have ym := (sp _).mp my
  apply ctl x y mx my
  intro i u mi
  exact ⟨fun m => ((eq _ mi).symm.trans (map_at xm m)) ▸ (ym.2 _ (sub _ mi)).2,
    fun m => ((eq _ mi).trans (map_at ym m)) ▸ (xm.2 _ (sub _ mi)).2⟩

theorem Frozen.control (fr : Frozen V J Z H x A B) (sp : Space V J Z)
    (mx : V.mem x Z) (az : V.sub A Z) (kj : V.sub K J) (ctl : Controls V Z A K) :
    V.sub B Z ∧ Controls V Z B K := by
  refine ⟨fun _ m => ((fr _).mp m).1,?_⟩
  intro y u my mu eq
  obtain ⟨z,mz,c⟩ := clamp sp mx my H
  obtain ⟨v,mv,d⟩ := clamp sp mx mu H
  rw [fr.read sp az my mz c,fr.read sp az mu mv d]
  apply control_apps sp kj ctl mz mv
  intro i mi
  have ij := kj _ mi
  by_cases h : V.mem i H
  · exact ((c _ ij).1 h).trans ((d _ ij).1 h).symm
  rw [(c _ ij).2 h,(d _ ij).2 h]
  exact map_at ((sp _).mp my) ((eq _ _ mi).mpr (((sp _).mp mu).2 _ ij).2)

theorem Frozen.equal (fr : Frozen V J Z H x A B) (gs : Frozen V J Z H y A C)
    (sp : Space V J Z) (mx : V.mem x Z) (my : V.mem y Z)
    (az : V.sub A Z) (kj : V.sub K J) (ctl : Controls V Z A K)
    (eq : ∀ i, V.mem i K → V.mem i H → V.app x i = V.app y i) :
    B = C := by
  apply V.laws.ext
  intro w
  by_cases mw : V.mem w Z
  · obtain ⟨u,mu,c⟩ := clamp sp mx mw H
    obtain ⟨v,mv,d⟩ := clamp sp my mw H
    rw [fr.read sp az mw mu c,gs.read sp az mw mv d]
    apply control_apps sp kj ctl mu mv
    intro i mi
    have ij := kj _ mi
    by_cases h : V.mem i H
    · rw [(c _ ij).1 h,(d _ ij).1 h,eq i mi h]
    exact ((c _ ij).2 h).trans ((d _ ij).2 h).symm
  rw [fr,gs]
  exact iff_of_false (fun h => mw h.1) (fun h => mw h.1)

theorem Frozen.field (fr : Frozen V J Z H x A B) (law : Data V J Z b c g μ)
    (mx : V.mem x Z) (ma : V.mem A c) : V.mem B c := by
  obtain ⟨az,K,fin,ctl⟩ := (law.led.1 _).mp ma
  obtain ⟨bz,control⟩ := fr.control law.alg.1 mx az fin.1 ctl
  exact (law.led.1 _).mpr ⟨bz,_,fin,control⟩

end
end IU11121.Spectra.FreshRows
