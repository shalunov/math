import B2SignedResponses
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

/-- Restrict the next letter by the visible second input prefix.
    The restricted order of choices uses this graph as its legal set. -/
def onTape (V : ZFCModel.{0}) (y m : V.obj) :=
  ∃ κ p n v N, moveTag V m κ p n v N ∧ takeBits V y n v

def secondFilter (V : ZFCModel.{0}) (R P D y S : V.obj) :=
  ∀ k m, V.mem k V.omega → V.mem m D →
    (V.atPair S (V.app P k) m ↔ V.atPair R (V.app P k) m ∧ onTape V y m)

theorem secondFilter.make (r : V.Map P V.omega X) (R D y : V.obj) :
    ∃ S, secondFilter V R P D y S := by
  obtain ⟨Q,h⟩ := V.relate X D (push R (V.env y))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∧
      ∃ κ p n v N a b c, s 1 = V.ordered κ a ∧ a = V.ordered b N ∧
        b = V.ordered p c ∧ c = V.ordered n v ∧ takeBits V (s 3) n v)
    (by unfold takeBits; sets16410)
  refine ⟨Q,fun k m w u => (h.2 _ _ (r.2 _ w).1 u).trans ?_⟩
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨κ,p,n,v,N,a,b,c,e,rfl,rfl,rfl,z⟩
    exact ⟨κ,p,n,v,N,e,z⟩
  rintro ⟨κ,p,n,v,N,e,z⟩
  exact ⟨κ,p,n,v,N,_,_,_,e,rfl,rfl,rfl,z⟩

theorem onTape.localRead (e : moveTag V m κ p n v N) (g : takeBits V y n v) :
    onTape V y m := ⟨_,_,_,_,_,e,g⟩

theorem onTape.exact (e : moveTag V m κ p n v N) (g : onTape V y m) : takeBits V y n v := by
  obtain ⟨_,_,_,_,_,h,t⟩ := g
  obtain ⟨_,_,rfl,rfl,_⟩ := e.inj h
  exact t


end IU13B2.Dyadic.InternalTree.Loom
