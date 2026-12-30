import B2OwnPathChoice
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

theorem pathNow.visible (h : pathNow a₂ D J X j θ n x y M₁ J₁ R)
    (s₁ : arenaSetup a₂ D i J K F A f)
    (m₀ : V.mem m (V.app j (V.app a₀.H δ)))
    (p₀ : policyIssue V (V.app j f) n x y M₁ J₁ m)
    (tag : moveTag V m ν p ℓ v N) : V.sub ℓ n := by
  obtain ⟨m',v',p',⟨_,_,_,_,_,t,_,o⟩,_⟩ := s₁.proposal h.cut.path h.state
  have k := (boardPoint.inj (p₀.symm.trans p')).2.2.2.2.1
  have e := recordAdd.last h.state.issues m₀
  rw [k,recordAdd.last h.state.issues v'] at e
  rw [e] at t o
  obtain ⟨_,_,rfl,_,_⟩ := tag.inj t
  rcases o with ⟨_,rfl⟩|⟨_,_,_,_,_,q,rfl,_⟩
  · exact fun _ z => (V.laws.empty_spec _ z).elim
  exact sub_succ (ord_mem V.omega_ord h.state.time) q

def pathMarker (a : issuedArena G a₀ ξ)
    (D X j n x y R m p l B k g w w' e E : V.obj) :=
  (l = V.empty ∧ B = X ∧ k = j ∧ w = w' ∧ e = E) ∨
  (V.mem w w' ∧ ∃ B₀ k₀ g₀ w₀ t u v, V.mem p n ∧ V.app R p = historyRow V B₀ k₀ g₀ w₀ t ∧
    V.mem t l ∧ widthStep V B₀ X B e w (fun r => V.mem r w₀) ∧
    (∀ z, V.mem z D → V.app k z = V.app e (V.app k₀ z)) ∧ V.sub (V.app e g₀) g ∧
    takeBits V x l u ∧ takeBits V y l v ∧
    oddWord V B (V.app k a.X) (V.app k ξ) (V.app k a.K) (V.app k a.j) m l u v g)

structure chosenStep (a : issuedArena G a₀ ξ)
    (D X j θ n x y R m ν p l B k g w w' e E X₂ j₂ μ Y : V.obj) : Prop where
  height : V.mem θ w
  inside : V.mem (V.app E ν) δ
  mark : pathMarker a D X j n x y R m p l B k g w w' e E
  back : widthStep V X B X₂ E w' (fun z => l ≠ V.empty → V.mem z w)
  cut : storedCut V D X₂ j₂ δ a₀.H a.κ a.ρ
  path : ∀ z, V.mem z D → V.app j₂ z = V.app E (V.app j z)
  answer : V.atPair (V.app j₂ a.Q) (V.app E m) (V.ordered μ Y)
  held : heldReply V D X₂ δ a₀.H a.κ a.ρ a.L a.j a.W₁ a.Z₁ (V.app E ν) B k g μ Y w'
  save : savesReplies V D X X₂ δ a₀.H a.κ a.ρ a.L a.j a.W₁ a.Z₁ θ E ν

end IU13B2.Dyadic.InternalTree.Loom
