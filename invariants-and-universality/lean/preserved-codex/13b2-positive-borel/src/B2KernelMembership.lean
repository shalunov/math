import B2KernelKernel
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



theorem rankedRoster.read (h : rankedRoster V A I K E F W R α r T p)
    (c : traceCongruence V W F) (u : V.mem x W) (v : V.mem y W) :
    ShortExtenderRead V F x y false ↔ V.mem (V.app p x) (V.app p y) := by
  refine ⟨fun l => (h.equation v _).mpr ⟨_,u,l,rfl⟩,?_⟩
  intro d
  obtain ⟨z,k,e,t⟩ := (h.equation v _).mp d
  exact (h.edges.2 _ _ u v).mp ((h.kernel c k u t v).mp ((h.edges.2 _ _ k v).mpr e))

theorem rankedRoster.membership (h : rankedRoster V A I K E F W R α r T p)
    (c : traceCongruence V W F) : subtreeMembership V F p := by
  intro x a k y b d
  have m := h.collapse.2.1.map
  rw [← map_at m k,← map_at m d]
  exact h.read c (pair_domain m k).1 (pair_domain m d).1

theorem rankedRoster.trace (h : rankedRoster V A I K E F W R α r T p)
    (u : V.mem x W) (v : V.mem y W) (c : traceCongruence V W F) :
    V.app p x = V.app p y ↔ ∀ z, V.mem z W →
      (ShortExtenderRead V F z x false ↔ ShortExtenderRead V F z y false) := by
  refine ⟨fun e z m => by rw [h.read c m u,h.read c m v,e],?_⟩
  intro a
  apply V.laws.ext
  intro i
  rw [h.equation u,h.equation v]
  exact ⟨fun ⟨z,l,w,b⟩ => ⟨_,l,(a _ l).mp w,b⟩,
    fun ⟨z,l,w,b⟩ => ⟨_,l,(a _ l).mpr w,b⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
