import B2EntrySymbol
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

variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}

def entryBack (ι : Inclusion V N₀) (ξ X : V.obj) (x y n' f' : N₀.obj)
    (n a b f : V.obj) :=
  V.mem n V.omega ∧ V.Map f n ξ ∧ V.sub a n ∧ V.sub b n ∧
    ι.j n = n' ∧ ι.j f = f' ∧ takeBits N₀ x n' (ι.j a) ∧ takeBits N₀ y n' (ι.j b) ∧
    V.mem (V.ordered n (V.ordered a (V.ordered b f))) X

theorem entryBack.make (h : N₀.mem n' N₀.omega) (m : N₀.Map f' n' (ι.j ξ))
    (e : sectionEntry N₀ (ι.j X) x' y' n' f') :
    ∃ n a b f, entryBack ι ξ X x' y' n' f' n a b f := by
  rw [← ι.natural] at h
  obtain ⟨n,nw,rfl⟩ := (ι.members _ _).mp h
  obtain ⟨f,r,rfl⟩ := rank_old_map ι nw m
  obtain ⟨u,v,_,_,_,p,q,rfl,rfl,rfl,t⟩ := e
  obtain ⟨a,i,rfl⟩ := old_word ι nw p.asSub
  obtain ⟨b,j,rfl⟩ := old_word ι nw q.asSub
  rw [← ι.ordered,← ι.ordered,← ι.ordered,ι.mem] at t
  exact ⟨n,a,b,f,nw,r,i,j,rfl,rfl,p,q,t⟩

theorem entryBack.arguments (h : entryBack ι ξ X x' y' n' f' n a b f)
    (v : levels V δ L) (o : V.Ordinal δ) (w : V.mem V.omega κ) (k : V.mem κ δ) :
    ∃ z, V.Map z V.omega (V.app L κ) ∧ entryArgs V z n a b := by
  have l := v.ordinals o (below_top k) _ ((ord_mem o k).1 _ w _ h.1)
  have sub {u} (e : V.sub u n) : V.mem u (V.app L κ) :=
    (v.2 _ (below_top k) _).mpr ⟨n,(ord_mem o k).1 _ w _ h.1,
      fun _ p => v.ordinals o (below_top (o.1 _ k _ ((ord_mem o k).1 _ w _ h.1))) _ (e _ p)⟩
  exact entryArgs.make l (sub h.2.2.1) (sub h.2.2.2.1)


end IU13B2.Dyadic.InternalTree.Loom
