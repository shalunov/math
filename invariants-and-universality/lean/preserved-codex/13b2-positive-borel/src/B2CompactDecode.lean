import B2CompactDisplay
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


theorem lightDisplay.read
    (h : savedLight G D U E T)
    (r : lightDisplay V D V.empty V.omega G.C U E T X δ ν β W N)
    (s : V.sub (V.app H ν) U)
    (w : ∀ z, V.mem z W ↔ V.Map z V.omega (V.app H ν))
    (a : ∀ c f, V.mem c G.C → V.Map f V.omega U →
      (V.atPair R c f ↔ sharpEMClause G U V.empty R c f))
    (x₁ : V.mem ν U) (x₂ : V.mem δ U) (x₃ : V.mem X U) (x₄ : V.mem β U) :
    replyReads G H δ X ν β U R N := by
  intro c z cc m
  have mu := fixedMapUp s m
  obtain ⟨p,_,p₁,_,p₂,_,p₃,_,p₄,y₄,k,u,v,d,q,t⟩ := r _ cc _ ((w _).mpr m)
  obtain ⟨b₁,m₁,t₁⟩ := sharp_assignment_push_exists x₁ mu
  obtain ⟨b₂,m₂,t₂⟩ := sharp_assignment_push_exists x₂ m₁
  obtain ⟨b₃,m₃,t₃⟩ := sharp_assignment_push_exists x₃ m₂
  obtain ⟨b₄,m₄,t₄⟩ := sharp_assignment_push_exists x₄ m₃
  have k₁ := (k.prepend mu m₁ t₁).mp u
  have k₂ := (k₁.prepend m₁ m₂ t₂).mp v
  have k₃ := (k₂.prepend m₂ m₃ t₃).mp d
  have k₄ := (k₃.prepend m₃ m₄ t₄).mp q
  exact ⟨_,_,_,_,m₁,m₂,m₃,t₁,t₂,t₃,m₄,t₄,t.trans (h.agree a cc y₄ m₄ k₄)⟩

end IU13B2.Dyadic.InternalTree.Loom
