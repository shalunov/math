import B2OwnRoundGenerate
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



/-- Root and child choices will be ground sets. No large truth predicate
    or reference to a future plan is needed to define them. -/
def startEntry (V : ZFCModel.{0}) (o δ ρ K j q Z₀ m : V.obj) :=
  ∃ μ N a b t h, m = V.ordered μ a ∧ a = V.ordered b N ∧ b = V.ordered o t ∧
    t = V.ordered o o ∧ h = V.ordered o m ∧ V.mem ρ μ ∧ V.mem μ δ ∧
    V.atPair N q Z₀ ∧ V.atPair K h j

theorem startEntry.test :
    startEntry V V.empty δ ρ K j q Z₀ m ↔
      ∃ μ N, moveTag V m μ V.empty V.empty V.empty N ∧ V.mem ρ μ ∧ V.mem μ δ ∧
        V.atPair N q Z₀ ∧ V.atPair K (V.ordered V.empty m) j := by
  constructor
  · rintro ⟨μ,N,_,_,_,_,rfl,rfl,rfl,rfl,rfl,h⟩
    exact ⟨μ,N,rfl,h⟩
  rintro ⟨μ,N,t,h⟩
  exact ⟨μ,N,_,_,_,_,t,rfl,rfl,rfl,rfl,h⟩

def startList (V : ZFCModel.{0}) (D δ ρ K j q Z₀ S₁ : V.obj) :=
  ∀ m, V.mem m S₁ ↔ V.mem m D ∧ startEntry V V.empty δ ρ K j q Z₀ m

theorem startList.make (V : ZFCModel.{0}) (D δ ρ K j q Z₀ : V.obj) :
    ∃ S₁, startList V D δ ρ K j q Z₀ S₁ := by
  exact V.cut D (push V.empty (push δ (push ρ (push K (push j (push q (V.env Z₀)))))))
    (fun s => startEntry V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by unfold startEntry; sets16410)

end IU13B2.Dyadic.InternalTree.Loom
