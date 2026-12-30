import B2StrictCopySeedAt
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


variable (u₁ : selectedSupport V X B j K Y N e I ℓ)
variable (d₁ : seedImage V X B j K I e A)

include u₁ d₁ in
theorem selectedSupport.seen (g : seedGenerators V X) (m : V.mem a I) : V.mem (V.app e a) A := by
  have k := u₁.domain
  have h := u₁.cover _ m
  obtain ⟨p,y,r,b⟩ := (g _ k).1
  have t : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → V.atPair (s 1) x x) := by
    apply relativeTicket.inside
    apply relativeTicket.atPair
  have c : ∀ x, V.mem x (V.app j K) → V.atPair (V.app j p) x x :=
    ((innerEmbedding.ofFull u₁.arrow u₁.source.trans u₁.high.trans).read t
      (push K (V.env p)) (by rintro (_|i); exact k; exact y)).mp b
  exact (d₁ _).mpr ⟨u₁.high.trans _ (u₁.arrow.1.2 _ k).1 _ h,p,y,K,k,r,_,m,c _ h⟩

include u₁ d₁ in
theorem selectedSupport.constant (g : seedGenerators V X) : V.Map j X A := by
  have k := u₁.domain
  have em (B : V.obj) : V.Map V.empty V.empty B :=
    ⟨fun _ u => (V.laws.empty_spec _ u).elim,fun _ u => (V.laws.empty_spec _ u).elim⟩
  have l := (u₁.seeds _).mpr (show DistinctFiniteSeed V ℓ V.empty from
    ⟨⟨_,V.laws.infinity.1.1,LevyGraph.of_map (em _)⟩,fun _ _ _ r => (V.laws.empty_spec _ r).elim⟩)
  refine ⟨u₁.arrow.1.1,?_⟩
  intro x m
  obtain ⟨D,w,f,v,r,b⟩ := (g _ k).2.1 _ m
  have t : relativeTicket V (fun _ s => ∀ y, V.mem y (s 0) → V.atPair (s 1) y (s 2)) := by
    apply relativeTicket.inside
    apply relativeTicket.atPair
  have c : ∀ y, V.mem y (V.app j K) → V.atPair (V.app j f) y (V.app j x) :=
    ((innerEmbedding.ofFull u₁.arrow u₁.source.trans u₁.high.trans).read t
      (push K (push f (V.env x))) (by rintro (_|_|i); exact k; exact v; exact m)).mp b
  exact ⟨(d₁ _).mpr ⟨(u₁.arrow.1.2 _ m).1,f,v,D,w,r,_,l,c _ (u₁.cover _ l)⟩,(u₁.arrow.1.2 _ m).2⟩

end IU13B2.Dyadic.InternalTree.Loom
