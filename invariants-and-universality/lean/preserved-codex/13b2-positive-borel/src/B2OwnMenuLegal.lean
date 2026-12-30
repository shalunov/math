import B2OwnMenuRead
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

variable {M₁ : V.obj}

/-- Both prefixes are already visible at time k. The two histories
    store the prior letters and the actual replies to them. -/
def legalLetter (V : ZFCModel.{0}) (δ o S₁ S₂ x y M₁ J k m : V.obj) :=
  ∃ μ p l v N, moveTag V m μ p l v N ∧ V.mem μ δ ∧
    ((V.mem m S₁ ∧ l = o) ∨
      ∃ n u r b, V.mem p k ∧ V.mem n k ∧ l = V.succ n ∧
        takeBits V x l u ∧ takeBits V y l v ∧ V.atPair J p r ∧ V.atPair M₁ p b ∧
        (∃ μ' p' v' N', moveTag V b μ' p' n v' N' ∧ takeBits V v n v') ∧
        V.atPair S₂ (V.ordered r u) m)

theorem legalLetter.timed (h : legalLetter V δ V.empty S₁ S₂ x y M₁ J k m)
    (w : V.mem k V.omega) (t : moveTag V m μ p n v N) : V.mem n (V.succ k) := by
  obtain ⟨_,_,_,_,_,z,_,u⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := t.inj z
  rcases u with ⟨_,rfl⟩|⟨l,_,_,_,_,lk,rfl,_⟩
  · exact zeroBeforeTick w
  have o := ord_mem V.omega_ord w
  apply (ord_compare (ordinal_succ_native (ord_mem o lk)) (ordinal_succ_native o)).resolve_left
  intro a
  exact not_self (((V.mem_succ _ _).mp (a _ (at_top _ _))).elim (fun r => o.1 _ lk _ r)
    (fun e => e ▸ lk))

end IU13B2.Dyadic.InternalTree.Loom
