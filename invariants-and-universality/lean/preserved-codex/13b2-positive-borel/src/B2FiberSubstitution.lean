import B2FiberAtoms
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

def fiberChange (V : ZFCModel.{0}) (f a b D C u : V.obj) :=
  V.Map u D C ∧ V.atPair (V.app f u) a b

include c₀ in
theorem fiberModel.lowMap (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C)
    (u₀ : V.Map u D C) : V.mem u A := by
  have s' := c₀.first
  have d := c₀.lowSubset i.sub
  have t := c₀.lowSubset k.sub
  rw [s'] at d t ⊢
  exact rank_map_mem c₀.low c₀.col d t u₀

include c₀ in
theorem fiberModel.reindex (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C)
    (u₀ : fiberChange V f a b D C u) (m : V.Map g₀ D X) (n : V.Map g₁ C X)
    (e : ∀ x, V.mem x D → V.app g₀ x = V.app g₁ (V.app u x)) :
    fiberValue V p g₀ a = fiberValue V p g₁ b := by
  have o := c₀.base
  apply V.laws.ext
  intro z
  have eq (l : V.mem z T) :
      V.mem z (fiberValue V p g₀ a) ↔ V.mem z (fiberValue V p g₁ b) := by
    obtain ⟨t',L',d,j',q,rfl⟩ := c₀.pull l
    obtain ⟨R,t,w,x⟩ := c₀.event j' i q m
    obtain ⟨S,s',y,r⟩ := c₀.event j' k q n
    have rule : relativeTicket V (fun _ s => ∀ h, V.mem h (s 0) →
        ∀ j l, V.atPair (s 1) j l → (V.atPair (s 2) h j ↔ V.atPair (s 3) h l)) := by
      apply relativeTicket.inside
      apply relativeTicket.eachEdge
      exact (relativeTicket.atPair _ _ _ _).iff (relativeTicket.atPair _ _ _ _)
    have step := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
      (push L' (push u (push R (V.env S)))) (by
        rintro (_|_|_|l')
        · exact c₀.lowSubset j'.sub
        · exact c₀.lowMap i k u₀.1
        · exact t
        exact s')
    have act : ∀ h, V.mem h L' → ∀ j l, V.atPair u j l → (V.atPair R h j ↔ V.atPair S h l) := by
      intro h y j l b'
      obtain ⟨u',v'⟩ := pair_domain u₀.1 b'
      rw [x _ _ y u',r _ _ y v',e _ u',map_at u₀.1 b']
    exact w.trans ((step.mp act _ j'.hit _ _ u₀.2).trans y.symm)
  exact ⟨fun l => (eq (c₀.target _ (c₀.value i m) _ l)).mp l,
    fun l => (eq (c₀.target _ (c₀.value k n) _ l)).mpr l⟩


end IU13B2.Dyadic.InternalTree.Loom
