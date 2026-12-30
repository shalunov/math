import B2GameSelect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

theorem roundLinks.signed
    (p : axisPacket (levyPresentation V δ) Q' π κ γ ξ T' U' A' Y')
    (a : axisHeights V δ ξ χ H J₀ Y η) (h₀ : V.mem K η)
    (c : placeClock V Z X)
    (s : roundLinks V Z L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (x₀ : V.app L₀ V.empty = V.app H χ)
    (q : planIn V (V.app H χ) P T J₁ z G₁ K F₁ A f)
    (r : roundMaps V Z L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (v : roundTurns V Z D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (xr : V.mem x (C V)) (yr : V.mem y (C V))
    (b₀ : C₁ = A' ∨ C₁ = Y')
    (t : ∀ i, V.mem i V.omega →
      V.mem (V.app B i) (V.app (V.app R₁ i) (V.app (sectionLevels V C₁ x y) (V.app d i)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V C₁ x y) ∧
      ((C₁ = A' ∧ V.atPair Q' x y) ∨ (C₁ = Y' ∧ ¬ V.atPair Q' x y)) := by
  obtain ⟨L,D,E,W,h,l,b,g,_⟩ := s.paired c.todoubleClock
  have o : earlierPlace V Z D₀ := by
    intro i w
    rcases s.outward _ w with ⟨j,_⟩|⟨k,u,z,_⟩
    · exact .inl j
    exact .inr ⟨k,u,z⟩
  obtain ⟨R,y₀,e⟩ := r.combine o c.todoubleClock h.series l b g
  obtain ⟨_,_,_,u,m⟩ := v.combine o c b g e
  refine stageLinks.signed p a h₀ h ((l.start c.todoubleClock).trans x₀) q y₀ u xr yr b₀ ?_
  intro n _ z
  obtain ⟨i,w,rfl⟩ := c.every _ z
  rw [(m _ w).1,(m _ w).2,(e _ w).2]
  exact t _ w

end IU13B2.Dyadic.InternalTree.Loom
