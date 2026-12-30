import B2OwnAlgebraRealize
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


theorem shiftClosed.adjoin (c : shiftClosed V i) (o : V.Ordinal κ) (w : V.mem V.omega i)
    (u : V.mem i κ) (v : levels V κ H) (a : V.mem x (V.app H i)) (b : V.mem y (V.app H i)) :
    V.mem (V.adjoin x y) (V.app H i) := by
  obtain ⟨k,l,q⟩ := c.nextRank o w u v (c.pair o w u v a b)
  have t := v.trans o (below_top (o.1 _ u _ l))
  have e := t _ q _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have g := t _ q _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine (v.2 _ (below_top u) _).mpr ⟨_,l,?_⟩
  intro z p
  rcases (V.adjoin_iff _ _ _).mp p with b|rfl
  · exact t _ e _ b
  exact g

theorem shiftClosed.finite (c : shiftClosed V i) (o : V.Ordinal κ) (w : V.mem V.omega i)
    (u : V.mem i κ) (v : levels V κ H) (a : FiniteSet V X) (s : V.sub X (V.app H i)) :
    V.mem X (V.app H i) := by
  obtain ⟨n,d,g,m,z,t⟩ := a
  obtain ⟨f,r,_,l,_⟩ := V.inverse m z t
  have h := v.ordinals o (below_top u)
  have b := chartFinite (V := V) (A := V.app H i)
    (fun _ j => h _ (o.2.1 _ u _ w _ j)) (fun _ _ => c.ordered o w u v)
    (fun _ _ => c.adjoin o w u v) n d f ⟨r.1,fun _ e => ⟨s _ (r.2 _ e).1,(r.2 _ e).2⟩⟩
  obtain ⟨j,k,y⟩ := c.nextRank o w u v b
  have g' := v.trans o (below_top (o.1 _ u _ k))
  refine (v.2 _ (below_top u) _).mpr ⟨_,k,?_⟩
  intro x e
  obtain ⟨p,q,rfl⟩ := l _ e
  exact (sharp_ambient_ordered_mem_fields g' (g' _ y _ (r.2 _ q).2)).2

end IU13B2.Dyadic.InternalTree.Loom
