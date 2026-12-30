import B2CarriedAcquire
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


theorem offersAt.receive
    (r : offersAt V D (readKit G) δ K f j c R)
    (tr : V.isTrans D) (kd : V.mem K D) (o : V.mem V.omega D)
    (pr : proposedWord V D (readKit G) c m ν p k n u v N)
    (fw : V.sub f w) (tag : V.atPair K (V.ordered w m) j) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧ V.atPair R χ z ∧
      letterRequest V D (readKit G) c m ν p k n u v N χ z := by
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y tr
  have d := (split (tr _ kd _ tag)).1
  have b := (split d).2
  have t := pr.tag
  unfold moveTag at t
  have nb := b
  rw [t] at nb
  have s := (split nb).2
  have l := (split s).1
  have a := (split l).2
  have nw := pr.2.1
  obtain ⟨_,h,_,_,au,_⟩ := pr.2.2.2.2.2.2
  exact r m b ν (split nb).1 p (split l).1 k (split a).1 n (tr _ o _ nw)
    u (split (tr _ h _ au)).2 v (split a).2 N (split s).2 w (split d).1 _ d rfl fw tag pr

end IU13B2.Dyadic.InternalTree.Loom
