import B2CompactRecoverWord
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


theorem rankFragment.exhibits
    (p : playBase G δ (V.ordered X w) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (t : V.mem τ β) (o : V.Ordinal β)
    (r : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w ν N β (V.succ β))
    (a : entrySymbol G c) (m : V.Map z V.omega (V.app L ν)) (k : entryArgs V z n u v)
    (y : V.atPair N c z) :
    V.mem (V.ordered n (V.ordered u (V.ordered v w))) X := by
  obtain ⟨_,_,_,row,g,_⟩ := r.values p l s (ordinal_succ_native o) (at_top _ _) t
  obtain ⟨H₁,d,rfl⟩ := row.localRank
  obtain ⟨_,fr⟩ := row.truth
  have zero := p.rank.1 _ p.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have b := p.stages.ordinals p.rank (at_top _ _) _ zero
  exact (a.read fr (d.trans row.height (at_top _ _)) (row.contains _ b) g m k).mp y

end IU13B2.Dyadic.InternalTree.Loom
