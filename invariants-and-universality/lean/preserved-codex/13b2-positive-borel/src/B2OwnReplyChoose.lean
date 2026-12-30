import B2OwnReplyTransport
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



theorem storedCut.pickReply
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (sym : lowerSymbol G c) (b₁ : lowerBendCode G q) (a₁ : bendArgs V Z₀ c)
    (test : fullSymbol G Z₂) (b₂ : bendSymbol G r) (a₂ : bendArgs V Z₁ Z₂)
    (low₀ : V.mem Z₀ (V.app a₀.H κ)) (low₁ : V.mem Z₁ (V.app a₀.H κ))
    (map₀ : V.Map Z₀ V.omega (V.app a₀.H κ)) (map₁ : V.Map Z₁ V.omega (V.app a₀.H κ))
    (kd : V.mem K D) (ld : V.mem L D) (jd : V.mem j D)
    (tag : m = V.ordered μ (V.ordered y N)) (md : V.mem μ δ) (km : V.mem κ μ)
    (hit : V.atPair N q Z₀) (act : V.atPair (V.app i' K) (V.ordered f m) (V.app i' j))
    (bound : V.mem θ δ) :
    ∃ ν Y χ z, V.mem θ ν ∧ V.mem μ ν ∧ V.mem ν δ ∧ V.mem χ δ ∧
      V.atPair (V.app i' L) (V.ordered f (V.ordered ν Y)) (V.app i' j) ∧ V.atPair Y r Z₁ ∧
      lowerRequest V T (readKit G) ν Y χ z ∧ stretches V T δ V.omega μ N c χ z := by
  have a := path.path
  have t := a.target
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y t
  have fe := (split (t _ (a.arrow.1.2 _ kd).1 _ act)).1
  have w := split fe
  subst m
  have y₀ := (split w.2).2
  have y₁ := split y₀
  have dt : V.mem δ T := a.fixed ▸ (a.arrow.1.2 _ a.height).1
  obtain ⟨C,ct,v,tr,_,y⟩ := a.tower.1 _ (t _ dt _ md) (ord_mem l.1.1.1 md)
  obtain ⟨z₁,z₂⟩ := path.childLevel path.below
  have sub := tr _ (y _ km _ z₁ z₂)
  have stock := path.collected s h l d₀ sym b₁ a₁ test b₂ a₂ low₀ low₁ kd ld jd
  obtain ⟨ν,nd,u,b₀,Y,_,_,_,rfl,_,_,rfl,e,z,χ,cd,c',_,r₁,r₂⟩ := stock _ w.2 _ md _
    y₁.2 _ y₁.1 _ y₀ rfl rfl _ w.1 _ fe rfl act _ ct v (fixedMapUp sub map₀)
    (fixedMapUp sub map₁) hit _ bound
  exact ⟨ν,Y,χ,c',u,b₀,nd,cd,e,z,r₁,r₂⟩


end IU13B2.Dyadic.InternalTree.Loom
