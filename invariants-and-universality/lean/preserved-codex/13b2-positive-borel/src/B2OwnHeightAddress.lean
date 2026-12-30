import B2OwnHeightKey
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


theorem wordStretch.lower_key (r : wordStretch V κ J W U N Z F A T π)
    (l : wordLetters V κ J U Z F L) (d : V.mem i κ)
    (v : levels V κ H) (u : V.mem α κ) (w : V.mem V.omega α) (c : shiftClosed V α)
    (a₀ : V.mem i α) (b : V.mem β α) (m : V.Map e A β)
    (h : V.mem a (V.app π (V.app L i))) :
    ∃ k, V.mem k (V.app H α) ∧ heightKey V U N Z F π e i a k := by
  obtain ⟨x,t,rfl⟩ := r.onto _ (r.tr _ (r.map.2 _ (l.map.2 _ d).1).1 _ h)
  obtain ⟨p,q⟩ := frontPiece.cut V (V.app Z x) i
  have o := r.ord
  have j := v.ordinals o (below_top u)
  have n := r.widths.2 _ t
  have k := m.2 _ (r.entry _ t).1
  have y : V.mem p (V.app H α) := by
    have g := (r.valid _ t).1
    refine c.finite o w u v (finite_sub (fun _ l => ((q _).mp l).1) (finite_map n.1 g)) ?_
    intro z s
    obtain ⟨a,b',rfl,a',t'⟩ := q.fields s
    exact c.ordered o w u v
      (j _ (o.2.1 _ u _ w _ (V.omega_ord.1 _ n.1 _ (pair_domain g a').1)))
      (j _ (o.2.1 _ u _ a₀ _ t'))
  obtain ⟨_,z⟩ := r.supports
  obtain ⟨_,f⟩ := r.symbols
  exact ⟨_,c.ordered o w u v (j _ (o.2.1 _ u _ b _ k.1))
      (c.ordered o w u v (j _ (o.2.1 _ u _ w _ n.1)) y),x,_,_,_,_,p,_,t,
    (r.map.2 _ t).2,n.2,(z.2 _ t).2,(f.2 _ t).2,k.2,q,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
