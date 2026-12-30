import B2RosterRecord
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

theorem descentBook.admit (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (o : V.mem β (V.succ j)) (t : V.mem τ β) (s : n = V.empty → β = j)
    (w : V.mem n V.omega) (a : V.Map f n ξ)
    (e : recordHit a₀ d (V.ordered p (V.ordered n v)) κ N ii)
    (q : freshRecord G a₀ d c X τ W A f n u v β κ N) :
    V.atPair K (V.ordered f (V.ordered κ (V.ordered (V.ordered p (V.ordered n v)) N))) β := by
  obtain ⟨T,U,D,H,U',D',H',Z,z,pair,_,law,clip,_⟩ := q
  have g := (a₀.table.1.2 _ e.1).1
  rw [e.2.1] at g
  refine (h.upper _ _ _).mpr ⟨h.words _ _ w a,(a₀.emb.mem _ _).mp g,o,
    ⟨t,f,_,κ,_,N,_,_,rfl,rfl,rfl,rfl,?_⟩,κ,p,n,v,N,rfl,w,a,s⟩
  exact pair.1.fragment a₀.levelsOk law.1 clip

theorem freshRecord.upperWidth (h : freshRecord G a₀ d c X τ W A f n u v β κ N) :
    V.mem κ δ ∧ V.mem V.omega κ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,k,_⟩ := h
  exact ⟨k.1,k.2.1⟩


end IU13B2.Dyadic.InternalTree.Loom
