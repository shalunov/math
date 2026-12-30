import B2OwnedRank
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


def sameRows (V : ZFCModel.{0}) (f i g j : V.obj) :=
  ∀ k x, V.atPair f k x → ∀ l y, V.atPair g l y →
    ∃ r, V.atPair i k r ∧ ∃ s, V.atPair j l s ∧ (V.mem x y ↔ V.mem r s)

theorem sameRows.ticket (V : ZFCModel.{0}) (f i g j : Nat) :
    relativeTicket V (fun _ s => sameRows V (s f) (s i) (s g) (s j)) := by
  unfold sameRows
  repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.output |
    apply relativeTicket.iff | apply relativeTicket.mem

def rowParallel (V : ZFCModel.{0}) (f i x y : V.obj) :=
  ∃ k, V.atPair f k x ∧ V.atPair i k y

theorem rowParallel.aligned (m : V.Map f D X) (n : V.Map i D A) (s : V.obj) :
    alignedCode V (rowParallel V f i) (V.ordered f s) (V.ordered i s) := by
  refine ⟨_,_,_,rfl,rfl,fun _ _ a => ?_,fun _ _ a => ?_⟩
  · have l := (n.2 _ (pair_domain m a).1).2
    exact ⟨_,l,_,a,l⟩
  have l := (m.2 _ (pair_domain n a).1).2
  exact ⟨_,l,_,l,a⟩

theorem sameRows.read {g : V.obj} (u : sameRows V f i g j)
    (m : V.Map f D X) (n : V.Map i D A) (l : V.Map g P X) (t : V.Map j P A)
    (s r F : V.obj) :
    ShortExtenderRead V F (V.ordered f s) (V.ordered g r) false ↔
      ShortExtenderRead V F (V.ordered i s) (V.ordered j r) false := by
  refine (rowParallel.aligned m n s).read (rowParallel.aligned l t r) ?_ F
  rintro x y z w ⟨k,a,b⟩ ⟨v,c,d⟩
  obtain ⟨_,e,_,h,z'⟩ := u _ _ a _ _ c
  rwa [← map_at n b,← map_at t d,map_at n e,map_at t h]

end IU13B2.Dyadic.InternalTree.Loom
