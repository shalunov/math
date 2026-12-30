import B2RivalDecode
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

/-- Transfer a particular lower table across two realizations of one
    upper fragment. Neither the words nor the two upper heights have
    to agree. The same lower table is recovered cell for cell. -/
theorem rankFragment.lowerTransfer
    (p : playBase G δ (V.ordered X f) τ W A)
    (p' : playBase G δ (V.ordered X w) τ W A)
    (l : Inaccessible V δ) (s : levels V δ L) (a : firstArenaRank V X δ τ)
    (v : rowLimit V γ H) (ob : V.mem β γ) (q : V.mem τ β)
    (k : V.Card κ) (ow : V.mem V.omega κ) (nk : V.mem ν κ)
    (high : V.mem γ j) (oj : V.Ordinal j) (j₀ : V.mem τ j)
    (oa : V.Ordinal α) (q₀ : V.mem τ α)
    (t : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν R β (plusThree V β))
    (u : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f κ N j (V.succ j))
    (u' : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w κ N α (V.succ α)) :
    ∃ b, V.mem τ b ∧ V.mem (plusThree V b) α ∧
      rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w ν R b (plusThree V b) := by
  obtain ⟨K,rk⟩ := levels.exists_of_ordinal k.1
  obtain ⟨E,R',z,zm,pr,w₀,e⟩ := (rowLimit.card k rk ow).parameters G nk R
  rw [← s.agree rk l.1.1 (below_top u.1) (at_top _ _)] at zm
  rw [← s.agree rk l.1.1 (below_top u.1) (below_top nk)] at w₀
  obtain ⟨c,_,sym⟩ := lowerIn.symbol G
  obtain ⟨U,D,_,r,d,_⟩ := u.values p l s (ordinal_succ_native oj) (at_top _ _) j₀
  obtain ⟨P,y,rfl⟩ := r.localRank
  obtain ⟨_,fr⟩ := r.truth
  have zero := p.rank.1 _ p.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have zv := p.stages.ordinals p.rank (at_top _ _) _ zero
  have atJ := (sym fr (y.trans r.height (at_top _ _)) (r.contains _ zv) d zm pr).mpr
    (lowerIn.encode p l s v a.1 ob q t.1 t w₀ e high oj y)
  obtain ⟨U',D',_,r',d',_⟩ := u'.values p' l s (ordinal_succ_native oa) (at_top _ _) q₀
  obtain ⟨P',y',rfl⟩ := r'.localRank
  obtain ⟨_,fr'⟩ := r'.truth
  have atA := (sym fr' (y'.trans r'.height (at_top _ _)) (r'.contains _ zv) d' zm pr).mp atJ
  obtain ⟨_,_,_,_,_,cells⟩ := t.values p l s (plusThree.ordinal (ord_mem v.ord ob))
    (below_top (below_top (at_top _ _))) q
  exact lowerIn.decode p' l s t.1 a oa y' atA w₀ e cells


end IU13B2.Dyadic.InternalTree.Loom
