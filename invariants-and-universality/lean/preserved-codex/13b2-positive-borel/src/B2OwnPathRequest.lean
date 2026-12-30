import B2OwnPathPast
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {p₂ k₂ u₂ v₂ N₂ m₂ B₂ R₄ H₂ g₁ g₂ j₂ C₂ E₂ W₂ W₃ : V.obj}

theorem arenaSetup.empty (h : arenaSetup a₂ D i J K F A f) :
    pathNow a₂ D J D i a₂.ρ V.empty V.empty V.empty V.empty V.empty V.empty := by
  refine ⟨h.pin,⟨?_,V.laws.infinity.1.1,fun _ p => p,fun _ p => p,blankWord _ _,blankWord _ _⟩,
    ⟨fun _ => rfl,?_⟩,⟨_,blankWord V V.omega⟩,fun _ p => (V.laws.empty_spec _ p).elim⟩
  · rw [h.start _ h.plan.region]
    exact h.plan.plan.start
  intro k _ l
  exact (V.laws.empty_spec _ (l.symm ▸ at_top V k)).elim

def parentHit (a : issuedArena G a₀ ξ) (D X j θ n x y R m p l : V.obj) :=
  ∃ B k g w t μ Y u v, V.mem p n ∧ V.app R p = historyRow V B k g w t ∧
    V.mem t V.omega ∧ l = V.succ t ∧ takeBits V x l u ∧ takeBits V y l v ∧
    V.atPair (V.app j a.S₂) (V.ordered (V.ordered μ Y) u) m ∧
    heldReply V D X δ a₀.H a.κ a.ρ a.L a.j a.W₁ a.Z₁ θ B k g μ Y w ∧
    ∃ α N, moveTag V m α p l v N

theorem pathNow.openingBound (h : pathNow a₂ D J X j θ n x y M₁ J₁ R)
    (s₁ : arenaSetup a₂ D i J K F A f) (z : n = V.empty)
    (m₀ : V.mem m (V.app j a₂.S₁)) (tag : moveTag V m μ p ℓ v N) : V.mem θ μ := by
  obtain ⟨μ',md,low,N',_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,_,_⟩ :=
    s₁.data.starts h.cut a₂.menu s₁.menuFirst _ m₀
  have t := (tag.inj (μ:=μ') (q:=V.empty) (i:=V.empty) (u:=V.empty) (T:=N') rfl).1
  rw [t,h.last.1 z]
  exact h.cut.smallFromImage md low

theorem pathNow.fromParent (h : pathNow a₂ D J X j θ n x y M₁ J₁ R)
    (b : priorLetter V n p ℓ v x y M₁ J₁ (V.app j a₂.S₂) m)
    (tag : moveTag V m ν p ℓ v N) :
    parentHit a₂ D X j θ n x y R m p ℓ := by
  obtain ⟨q,t,_,rfl,s,r,w,b,g,⟨_,_,_,_,_,a,rfl,_⟩,u,z,c⟩ := b
  obtain ⟨B,k,b₀,w₁,t₀,μ,Y,e,l,y₀,m₀,h₀⟩ := h.prior _ q
  rw [map_at h.state.answers w] at m₀
  rw [map_at h.state.issues g] at y₀
  rw [y₀.length a] at l e
  rw [m₀] at c
  exact ⟨B,k,b₀,w₁,_,μ,Y,u,v,q,e,l,rfl,z,s,c,h₀,_,_,tag⟩

end IU13B2.Dyadic.InternalTree.Loom
