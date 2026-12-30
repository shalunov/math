import B2OwnRoomMove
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

def historyRow (V : ZFCModel.{0}) (B k g w l : V.obj) :=
  V.ordered B (V.ordered k (V.ordered g (V.ordered w l)))

theorem historyRow.inj (e : historyRow V B k g₁ w ℓ = historyRow V B₂ k₂ g₂ W₂ θ) :
    B = B₂ ∧ k = k₂ ∧ g₁ = g₂ ∧ w = W₂ ∧ ℓ = θ := by
  obtain ⟨a,t⟩ := ordered_inj (M:=V) e
  obtain ⟨b,u⟩ := ordered_inj t
  obtain ⟨c,r⟩ := ordered_inj u
  exact ⟨a,b,c,ordered_inj r⟩

def rowTag (V : ZFCModel.{0}) (m l : V.obj) :=
  ∃ μ p v N, moveTag V m μ p l v N

theorem rowTag.length (h : rowTag V m ℓ) (e : moveTag V m μ p n v N) : ℓ = n := by
  obtain ⟨_,_,_,_,w⟩ := h
  exact (w.inj e).2.2.1

theorem moveTag.image (e : IU13B1.Large.Elementary V X Y E) (s : V.isTrans X) (t : V.isTrans Y)
    (h : moveTag V m μ p n v N) (a : V.mem m X) :
    moveTag V (V.app E m) (V.app E μ) (V.app E p) (V.app E n) (V.app E v) (V.app E N) := by
  unfold moveTag at *
  subst m
  have b := (sharp_ambient_ordered_mem_fields s a).2
  have c := (sharp_ambient_ordered_mem_fields s b).1
  have d := (sharp_ambient_ordered_mem_fields s c).2
  rw [e.ordered s t a,e.ordered s t b,e.ordered s t c,e.ordered s t d]

def oldReplies (a : issuedArena G a₀ ξ) (D X θ n M₁ J₁ R : V.obj) :=
  ∀ p, V.mem p n → ∃ B k g w l μ Y, V.app R p = historyRow V B k g w l ∧
    V.mem l V.omega ∧ rowTag V (V.app M₁ p) l ∧ V.app J₁ p = V.ordered μ Y ∧
    heldReply V D X δ a₀.H a.κ a.ρ a.L a.j a.W₁ a.Z₁ θ B k g μ Y w

def lastLimit (V : ZFCModel.{0}) (ρ d M₁ n θ : V.obj) :=
  (n = V.empty → θ = ρ) ∧
    ∀ k, V.mem k V.omega → n = V.succ k → V.app d (V.app M₁ k) = θ

structure pathNow (a : issuedArena G a₀ ξ) (D J X j θ n x y M₁ J₁ R : V.obj) : Prop where
  cut : storedCut V D X j δ a₀.H a.κ a.ρ
  state : openAt a j J n x y M₁ J₁
  last : lastLimit V a.ρ (V.app j a.d) M₁ n θ
  rows : ∃ U, V.Map R n U
  prior : oldReplies a D X θ n M₁ J₁ R

end IU13B2.Dyadic.InternalTree.Loom
