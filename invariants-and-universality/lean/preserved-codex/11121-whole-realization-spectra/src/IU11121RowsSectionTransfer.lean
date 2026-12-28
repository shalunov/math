import IU11121RowsLocalTransfer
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

theorem BaseChange.neighborhood_sub (h : BaseChange V W ι)
    (sp : Space V J Z) (sp' : Space W (ι J) Z') (sz : V.sub S Z)
    (kj : V.sub K J) (nb : Neighborhood V Z S K U)
    (sub : W.sub (ι S) A₁) (ctl : Controls W Z' A₁ (ι K)) : W.sub (ι U) A₁ := by
  have sz' := h.bit_space sp sp' (S:=Z) (fun _ m => m)
  intro u mu
  obtain ⟨w,mw,rfl⟩ := (h.members _ _).mp mu
  have m := ((nb _).mp mw).1
  obtain ⟨x,mx,eq⟩ := (nb.read sp sz kj m).mp mw
  have hit := sub _ ((h.mem _ _).mpr mx)
  refine (control_apps sp' ((h.sub _ _).mpr kj) ctl (sz' _ ((h.mem _ _).mpr (sz _ mx)))
    (sz' _ ((h.mem _ _).mpr m)) ?_).mp hit
  intro t mt
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mt
  rw [h.app ((sp _).mp (sz _ mx)) (kj _ mi),h.app ((sp _).mp m) (kj _ mi),eq _ mi]

theorem SectionsBounded.transfer (bd : SectionsBounded V J Z c μ H S)
    (h : BaseChange V W ι) (std : StandardApp V) (std' : StandardApp W)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (sz : V.sub S Z) (cl : ProductClosure W (ι J) Z' (ι S) A₁) :
    SectionsBounded W (ι J) Z' c' μ' (ι H) A₁ := by
  obtain ⟨z,cz,nz,lo⟩ := bd
  refine ⟨ι z,h.cut cz,fun e => nz (h.inject (e.trans h.empty.symm)),?_⟩
  intro u D E mu md ad fe
  obtain ⟨uz,L,fin,ctl⟩ := (Q.led.1 _).mp md
  obtain ⟨K,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  have fk : FiniteSubset V.toSets K J := ⟨kj,h.reflect_finite fin.2⟩
  obtain ⟨m,near⟩ := (cl _).mp mu
  obtain ⟨w',mw',eq⟩ := near _ fin
  obtain ⟨w,mw,rfl⟩ := (h.members _ _).mp mw'
  obtain ⟨U,nb⟩ := neighborhood V Z S K
  have um := nb.field P sz fk
  have wz := sz _ mw
  obtain ⟨B,fb⟩ := frozen std J Z H w U
  have mb := P.field (fb.field P wz um)
  have lower := (h.sub _ _).mpr (lo w U B mw um (nb.control sz).1 fb)
  refine join_sub (V:=W) lower (h.local_lower P Q mb (fe.field Q m md) ?_)
  have sz' := h.bit_space P.alg.1 Q.alg.1 sz
  have ud := h.neighborhood_sub P.alg.1 Q.alg.1 sz kj nb (join_sub (V:=W) (cl.contains sz') ad) ctl
  obtain ⟨G,fg⟩ := frozen std' (ι J) Z' (ι H) (ι w) D
  rw [← fg.equal fe Q.alg.1 (sz' _ mw') m uz fin.1 ctl (fun _ k _ => eq _ k)]
  intro a ma
  obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp ma
  obtain ⟨tz,v,mv,cv⟩ := (fb _).mp mt
  exact (fg _).mpr ⟨h.bit_space P.alg.1 Q.alg.1 (P.sub mb) _ ((h.mem _ _).mpr mt),_,
    ud _ ((h.mem _ _).mpr mv),h.clamp ((P.alg.1 _).mp wz) ((P.alg.1 _).mp tz)
    ((P.alg.1 _).mp (((nb _).mp mv).1)) cv⟩

end
end IU11121.Spectra.FreshRows
