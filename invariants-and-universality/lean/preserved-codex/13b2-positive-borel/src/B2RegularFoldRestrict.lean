import B2RegularFoldLimits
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


theorem foldLeast.restrict (r : rowLimit V θ L)
    (u : V.mem U (V.app L θ)) (w : V.mem W (V.app L θ))
    (h : foldLeast V n A B U W H) :
    ∃ P, V.mem P (V.app L θ) ∧ foldLeast V n A B U W P := by
  obtain ⟨P,p⟩ := V.relate (V.power U) (V.power W) (V.env H)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel (V.power U) (V.power W) P (fun x y => V.atPair H x y) at p
  refine ⟨P,r.rel (r.power u) (r.power w) p,?_⟩
  intro D E
  rw [← h D E]
  constructor
  · intro v
    obtain ⟨x,y,a,b,c⟩ := p.1 _ v
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) c
    exact (p.2 _ _ a b).mp v
  intro a
  obtain ⟨l,q,_⟩ := (h _ _).mp a
  exact (p.2 _ _ ((V.laws.power_spec _ _).mpr l) ((V.laws.power_spec _ _).mpr q)).mpr a

end IU13B2.Dyadic.InternalTree.Loom
