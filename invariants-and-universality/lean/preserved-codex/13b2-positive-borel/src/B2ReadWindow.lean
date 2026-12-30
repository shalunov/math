import B2ReplyFrame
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


def moveTag (V : ZFCModel.{0}) (m κ p n v N : V.obj) :=
  m = V.ordered κ (V.ordered (V.ordered p (V.ordered n v)) N)

theorem moveTag.inj (a : moveTag V m κ p n v N) (b : moveTag V m μ q i u T) :
    κ = μ ∧ p = q ∧ n = i ∧ v = u ∧ N = T := by
  obtain ⟨k,y⟩ := ordered_inj (a.symm.trans b)
  obtain ⟨z,t⟩ := ordered_inj y
  obtain ⟨h,g⟩ := ordered_inj z
  obtain ⟨j,l⟩ := ordered_inj g
  exact ⟨k,h,j,l,t⟩

theorem moveTag.lift (ι : Inclusion V N₀) :
    moveTag N₀ (ι.j m) (ι.j κ) (ι.j p) (ι.j n) (ι.j v) (ι.j N) ↔ moveTag V m κ p n v N := by
  unfold moveTag
  rw [← ι.ordered,← ι.ordered,← ι.ordered,← ι.ordered]
  exact ⟨ι.inj _ _,congrArg _⟩

def tagWindow (V : ZFCModel.{0}) (ξ y f m : V.obj) :=
  ∃ κ p n v N, moveTag V m κ p n v N ∧ V.Map f n ξ ∧ takeBits V y n v

theorem tagWindow.code (V : ZFCModel.{0}) (ξ y f m : Nat) :
    V.D (fun s => tagWindow V (s ξ) (s y) (s f) (s m)) := by
  have u : V.D (fun s => ∃ κ p n v N a b c, s m = V.ordered κ a ∧
      a = V.ordered b N ∧ b = V.ordered p c ∧ c = V.ordered n v ∧
      V.Map (s f) n (s ξ) ∧ takeBits V (s y) n v) := by
    unfold takeBits
    sets16410
  obtain ⟨φ,h⟩ := u
  refine ⟨φ,fun s => (h s).trans ?_⟩
  constructor
  · rintro ⟨κ,p,n,v,N,_,_,_,e,rfl,rfl,rfl,a,b⟩
    exact ⟨κ,p,n,v,N,e,a,b⟩
  rintro ⟨κ,p,n,v,N,e,a,b⟩
  exact ⟨κ,p,n,v,N,_,_,_,e,rfl,rfl,rfl,a,b⟩
/-
    a = V.ordered b N ∧ b = V.ordered p c ∧ c = V.ordered n v ∧
    V.Map (s f) n (s ξ) ∧ takeBits V (s y) n v)
  unfold takeBits
  sets16410 -/

theorem commonDomain (a : V.Map f i ξ) (b : V.Map f j ξ) : i = j := by
  exact V.laws.ext _ _ fun x => ⟨fun u => (pair_domain b (a.2 _ u).2).1,
    fun u => (pair_domain a (b.2 _ u).2).1⟩


end IU13B2.Dyadic.InternalTree.Loom
