import B2OwnSliceClosure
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


theorem markedRoom.build (g : SharpEMGrammarAt V B s K) (t : V.isTrans X)
    (a : ∀ i, V.mem (s i) X) (c : roomClosed V X (s 1) (s 2))
    (p : sharpClassSat V.mem (fun x => V.mem x X) s sharpEMCondensationProbe) :
    markedRoom V B X s K := by
  have u := p
  unfold sharpEMCondensationProbe at u
  simp only [sharp_sat_and_class] at u
  have f := (sharp_actual_em_union_sentence (C := fun i => V.mem i X)
    (fun x y k l => t x k y l) s a).mp u.2.2.2.2.1
  rw [g.omega,g.zero] at c
  refine ⟨g,⟨t,⟨?_,f,?_⟩,g.marked ▸ a 8,g.omega ▸ a 1,a⟩,p⟩
  · intro x y i j
    obtain ⟨z,v,rfl⟩ := c.1 x i y j
    exact v
  intro b wb
  obtain ⟨L,k,h,l⟩ := c.2 b wb
  refine ⟨_,k,fun z => ⟨h z,?_⟩⟩
  rintro ⟨i,t,u,rfl⟩
  exact l i t u

end IU13B2.Dyadic.InternalTree.Loom
