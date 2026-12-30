import B2CompactNext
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


theorem nextIn.decode
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (m : V.mem ν δ) (t : V.mem τ β) (o : V.Ordinal β)
    (h : levels V (plusThree V β) H) (lim : firstArenaRank V X δ τ)
    (e₀ : ∀ z, V.mem z J ↔ V.Map z V.omega (V.app L ν))
    (eq : ∀ c x, V.mem c G.C → V.mem x J → (V.atPair N c x ↔ V.atPair R c x))
    (cells : ∀ c z, V.atPair N c z → V.mem c G.C ∧ V.Map z V.omega (V.app L ν))
    (next : nextIn G (V.app H (plusThree V β)) β (V.ordered X f) δ ν J R) :
    ∃ w, V.sub f w ∧ playBase G δ (V.ordered X w) τ W A ∧
      rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w ν N β (V.succ β) := by
  obtain ⟨_,_,_,_,w,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,b,rfl,rfl,rfl,entry,rfl,at₀⟩ := next
  obtain ⟨rfl,rfl⟩ := ordered_inj z
  have tr := p.stages.trans p.rank (at_top _ _)
  have x := (sharp_ambient_ordered_mem_fields tr p.parameter).1
  have u := (sharp_ambient_ordered_mem_fields tr (tr _ x _ entry)).2
  have y := (sharp_ambient_ordered_mem_fields tr (sharp_ambient_ordered_mem_fields tr u).2).2
  have pw : playBase G δ (V.ordered X w) τ W A :=
    ⟨p.rank,p.stages,p.large,rank_limit_closed_ordered p.stages p.rank lim.1 x y,p.stock⟩
  exact ⟨w,b,pw,lightIn.decode pw l s m t o h e₀ cells
    (lightIn.congr at₀ (fun _ _ c a => (eq _ _ c a).symm))⟩

end IU13B2.Dyadic.InternalTree.Loom
