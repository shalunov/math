import B2CompactSymbol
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


theorem nextIn.encode
    (p : playBase G δ (V.ordered X w) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (t : V.mem τ β) (o : V.Ordinal β) (h : levels V (plusThree V β) H)
    (e₀ : ∀ z, V.mem z J ↔ V.Map z V.omega (V.app L ν))
    (eq : ∀ c x, V.mem c G.C → V.mem x J → (V.atPair N c x ↔ V.atPair R c x))
    (entry : V.mem (V.ordered n (V.ordered u (V.ordered v w))) X)
    (pr : V.sub f w)
    (r : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w ν N β (V.succ β)) :
    nextIn G (V.app H (plusThree V β)) β (V.ordered X f) δ ν J R := by
  have a := (lightIn.encode p l s (lightReserve.rank s l (fun _ h => h)) t o h e₀ r).congr eq
  have ob := plusThree.ordinal o
  have t' : V.mem τ (plusThree V β) := below_top (below_top (below_top t))
  have tr := h.trans ob (at_top _ _)
  have m := h.mono ob (at_top _ _) t'
  rw [h.agree p.stages ob (below_top t') (at_top _ _)] at m
  have pair := m _ p.parameter
  obtain ⟨x,g⟩ := sharp_ambient_ordered_mem_fields tr pair
  have y := tr _ x _ entry
  obtain ⟨b₀,b₁⟩ := sharp_ambient_ordered_mem_fields tr y
  obtain ⟨b₂,b₃⟩ := sharp_ambient_ordered_mem_fields tr b₁
  have b₄ := (sharp_ambient_ordered_mem_fields tr b₃).1
  have d' := column_level h (ob.1 _ t' _ p.large)
  rw [h.agree s ob (below_top (ob.1 _ t' _ p.large)) (at_top _ _)] at d'
  exact ⟨_,x,_,rank_subset_mem h g pr,_,g,_,b₀,_,b₂,_,b₄,_,b₃,_,b₁,_,y,_,pair,_,d',
    rfl,pr,rfl,rfl,rfl,entry,rfl,a⟩

end IU13B2.Dyadic.InternalTree.Loom
