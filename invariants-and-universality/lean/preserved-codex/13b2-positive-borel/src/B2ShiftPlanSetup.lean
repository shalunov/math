import B2ShiftPlanLarge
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


variable {J₁ d₁ d₂ U₁ F₁ F₂ O₁ : V.obj}

theorem axisPacket.forPlan (p₀ : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : actualAlphabet V δ) (w : Woodin V δ)
    (p : openPlan V O₁ T' E z G₁ K F₁ A f) :
    ∃ χ H K₀ Y η, axisHeights V δ ξ χ H K₀ Y η ∧
      planIn V (V.app H χ) O₁ T' E z G₁ K F₁ A f ∧ V.mem K η := by
  obtain ⟨χ,H,K₀,Y,η,h,t⟩ := p₀.contains a w [O₁,T',E,G₁,K,F₁,A,f]
  refine ⟨χ,H,K₀,Y,η,h,⟨p,?_,?_,?_,?_,?_,?_,?_,?_⟩,(t K (by simp)).2 p.bound⟩
  all_goals exact (t _ (by simp)).1

theorem markedWords.fromMap
    (l : V.Map d V.omega V.omega) (w : V.Map R X B)
    (m : ∀ n, V.mem n V.omega → V.mem n X → V.mem (V.app R n) (V.app L n))
    (g : ∀ k n j, V.mem k V.omega → V.mem n V.omega → chartPred V I k n →
      StageArrow V J k (V.succ n) j → V.mem k X →
        V.mem (V.app d k) (V.app d (V.succ n)) ∧ V.sub (V.app j (V.app R k)) (V.app R (V.succ n))) :
    markedWords V L I J X R d :=
  ⟨l,fun _ a b => ⟨m _ a b,(w.2 _ b).2⟩,fun _ _ _ _ z => map_at w z,g⟩

end IU13B2.Dyadic.InternalTree.Loom
