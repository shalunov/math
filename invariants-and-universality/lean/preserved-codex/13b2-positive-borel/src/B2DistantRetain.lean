import B2DistantStart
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


theorem upperPath.fixedLower (p : upperPath V D T i δ W)
    (ed : V.mem η δ) (a : Inaccessible V η) (mt : V.mem (V.app W η) T)
    (e : Elementary V T B j) (b : V.isTrans B) (fix : ∀ t, V.mem t η → V.app j t = t) :
    ∀ x, V.mem x (V.app W η) → V.app j x = x := by
  have v := p.root.base
  have o := p.root.large.1.1
  obtain ⟨H₀,v₀⟩ := v.restrict o ed
  have eq := v.agree v₀ o (below_top ed) (at_top _ _)
  rw [eq] at mt ⊢
  obtain ⟨k,small,comm⟩ := fixedRestrict e p.target b mt
  have tr := e.transitive p.target b mt (v₀.trans a.1.1 (at_top _ _))
  have holds : ∀ i, V.mem i η → V.app k i = i := fun _ h =>
    (comm _ (v₀.ordinals a.1.1 (at_top _ _) _ h)).trans (fix _ h)
  intro x hx
  rw [← comm _ hx]
  obtain ⟨α,r,s⟩ := (v₀.2 _ (at_top _ _) _).mp hx
  have m := inaccessible_no_last_rank a _ r
  have t := Emb.fixed_below v₀ a.1.1 ⟨a.1,.inr a.2.1⟩ (at_top _ _) small tr holds m
  exact t.2 _ ((v₀.2 _ (below_top m) _).mpr ⟨_,at_top _ _,s⟩)

theorem upperPath.retain (p : upperPath V D T i δ W)
    (ed : V.mem η δ) (a : Inaccessible V η) (mt : V.mem (V.app W η) T)
    (st : stageLevel V T η (V.app W η))
    (e : Elementary V T B j) (b : V.isTrans B) (fix : ∀ t, V.mem t η → V.app j t = t)
    (h : V.app j η = η) :
    V.mem (V.app W η) B ∧ stageLevel V B η (V.app W η) ∧ V.app j (V.app W η) = V.app W η := by
  have md : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have l := (stageLevel.image e p.target b (p.target _ md _ ed) mt).mp st
  rw [h] at l
  have sub : V.sub (V.app W η) B := by
    intro x v
    have y := (e.1.2 _ (p.target _ mt _ v)).1
    rwa [p.fixedLower ed a mt e b fix x v] at y
  have eq := l.agrees b sub p.root.base p.root.large.1.1 ed
  exact ⟨eq ▸ (e.1.2 _ mt).1,eq ▸ l,eq⟩

end IU13B2.Dyadic.InternalTree.Loom
