import B2OwnPlayWidth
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


def boardMenu (V : ZFCModel.{0}) (δ P S₁ S₂ d Y R : V.obj) :=
  ∀ n x y M₁ J, V.mem (boardPoint V V.empty n x y M₁ J) Y → ∀ m, V.mem m P →
    (V.atPair R (boardPoint V V.empty n x y M₁ J) m ↔
      canIssue V δ V.empty S₁ S₂ d n x y M₁ J m)

theorem boardTable.menu (z₀ : boardTable V δ P S₁ S₂ d G₁ Y R)
    (w : V.Map d P δ) (ι : Inclusion V N₀) :
    boardMenu N₀ (ι.j δ) (ι.j P) (ι.j S₁) (ι.j S₂) (ι.j d) (ι.j Y) (ι.j R) := by
  intro n x y M₁ J t m q
  obtain ⟨s,l,e⟩ := (ι.members _ _).mp t
  obtain ⟨_,_,_,_,_,rfl,p⟩ := (z₀.entries _).mp l
  have f := e
  rw [boardPoint.lift,ι.zero] at f
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj f
  obtain ⟨a,b,rfl⟩ := (ι.members _ _).mp q
  rw [←e,ι.graph,z₀.moves _ _ _ _ _ p _ b,canIssue.agree ι p.issues w p.time b]

theorem boardTable.totalLift (ι : Inclusion V N₀)
    (h : ∀ u, V.mem u Y → ∃ m, V.mem m P ∧ V.atPair R u m) :
    ∀ u, N₀.mem u (ι.j Y) → ∃ m, N₀.mem m (ι.j P) ∧ N₀.atPair (ι.j R) u m := by
  intro u v
  obtain ⟨_,p,rfl⟩ := (ι.members _ _).mp v
  obtain ⟨_,a,b⟩ := h _ p
  exact ⟨_,(ι.mem _ _).mpr a,(ι.graph _ _ _).mpr b⟩

end IU13B2.Dyadic.InternalTree.Loom
