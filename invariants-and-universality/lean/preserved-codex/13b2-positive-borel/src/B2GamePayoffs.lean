import B2GameSigned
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

theorem roundLinks.negative
    (p : axisPacket (levyPresentation V δ) Q' π κ γ ξ T' U' A' Y')
    (a : axisHeights V δ ξ χ H J₀ Y η) (h₀ : V.mem K η)
    (c : placeClock V Z X)
    (s : roundLinks V Z L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (x₀ : V.app L₀ V.empty = V.app H χ)
    (q : planIn V (V.app H χ) P T J₁ z G₁ K F₁ A f)
    (r : roundMaps V Z L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (v : roundTurns V Z D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (xr : V.mem x (C V)) (yr : V.mem y (C V))
    (u : bitHistory V M₁ I J N L R b x y W)
    (m : spacedWords V d)
    (t : ∀ i, V.mem i V.omega → V.mem (V.app B i) (V.app (V.app R₁ i)
      (V.app (sectionLevels V Y' (V.app L (V.app W i)) (V.app R (V.app W i))) (V.app d i)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V Y' x y) ∧ ¬ V.atPair Q' x y := by
  have z : ∀ i, V.mem i V.omega → V.mem (V.app B i) (V.app (V.app R₁ i)
      (V.app (sectionLevels V Y' x y) (V.app d i))) := by
    intro i w
    have g := (u.2.2 _ w).1.2
    rw [m.negative Y' w g.1 g.2]
    exact t _ w
  have g := (s.signed p a h₀ c x₀ q r v xr yr (.inr rfl) z).1
  exact ⟨g,(p.outer.negative _ _ xr yr).mp (sectionLevels.passes.mp
    (g.pass (scaleRequests.answer V)))⟩

theorem roundLinks.positive
    (p : axisPacket (levyPresentation V δ) Q' π κ γ ξ T' U' A' Y')
    (a : axisHeights V δ ξ χ H J₀ Y η) (h₀ : V.mem K η)
    (c : placeClock V Z X)
    (s : roundLinks V Z L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (x₀ : V.app L₀ V.empty = V.app H χ)
    (q : planIn V (V.app H χ) P T J₁ z G₁ K F₁ A f)
    (r : roundMaps V Z L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (v : roundTurns V Z D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (xr : V.mem x (C V)) (yr : V.mem y (C V))
    (u : bitHistory V M₁ I J N L R b x y W)
    (m : spacedWords V d)
    (h : V.Map L M₁ (C V)) (g : dropped V D)
    (t : ∀ i, V.mem i V.omega → V.mem (V.app B i) (V.app (V.app R₁ i)
      (V.app (sectionLevels V A' (V.app R (V.app W i)) (V.app D (V.app L (V.app W i)))) (V.app d i)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V A' y (V.app D x)) ∧ V.atPair Q' y (V.app D x) := by
  have z : ∀ i, V.mem i V.omega → V.mem (V.app B i) (V.app (V.app R₁ i)
      (V.app (sectionLevels V A' y (V.app D x)) (V.app d i))) := by
    intro i w
    have e := (u.2.2 _ w).1.2
    rw [m.positive g A' w xr (h.2 _ (u.1.2 _ w).1).1 e.1 e.2]
    exact t _ w
  have j := (g.1.2 _ xr).1
  have l := (s.signed p a h₀ c x₀ q r v yr j (.inl rfl) z).1
  exact ⟨l,(p.outer.positive _ _ yr j).mp (sectionLevels.passes.mp
    (l.pass (scaleRequests.answer V)))⟩

end IU13B2.Dyadic.InternalTree.Loom
