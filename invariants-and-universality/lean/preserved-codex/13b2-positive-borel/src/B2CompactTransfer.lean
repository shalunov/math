import B2CompactMarked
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


/-- Existence of an extension with a given upper row is read by the
    retained reply itself. Its two instantiations may have different marks
    and different words. Only the strict width gap is needed. -/
theorem rankFragment.nextTransfer {f₀ : V.obj}
    (p : playBase G δ (V.ordered X f) τ W A)
    (p' : playBase G δ (V.ordered X f₀) τ W A)
    (l : Inaccessible V δ) (s : levels V δ L) (lim : firstArenaRank V X δ τ)
    (k : V.Card κ) (ow : V.mem V.omega κ) (nk : V.mem ν κ)
    (oj : V.Ordinal j) (tj : V.mem τ j) (ob : V.Ordinal β) (tb : V.mem τ β)
    (a : entrySymbol G c) (z₀ : V.Map z V.omega (V.app L ν)) (args : entryArgs V z n u v)
    (hit : V.atPair N c z) (fw : V.sub f w)
    (t : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X w ν N j (V.succ j))
    (r : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f κ Y j (plusThree V j))
    (r' : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f₀ κ Y β (plusThree V β)) :
    ∃ b, V.sub f₀ b ∧ V.mem (V.ordered n (V.ordered u (V.ordered v b))) X ∧
      rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X b ν N β (V.succ β) := by
  obtain ⟨K,rk⟩ := levels.exists_of_ordinal k.1
  obtain ⟨E,R,z',zm,pr,w₀,e⟩ := (rowLimit.card k rk ow).parameters G nk N
  rw [← s.agree rk l.1.1 (below_top r.1) (at_top _ _)] at zm
  rw [← s.agree rk l.1.1 (below_top r.1) (below_top nk)] at w₀
  have pw : playBase G δ (V.ordered X w) τ W A :=
    ⟨p.rank,p.stages,p.large,t.pushed s hit,p.stock⟩
  obtain ⟨_,_,_,_,_,cells⟩ := t.values pw l s (ordinal_succ_native oj) (at_top _ _) tj
  obtain ⟨_,_,sym⟩ := nextIn.symbol G
  obtain ⟨_,_,_,h,d,_⟩ := r.values p l s (plusThree.ordinal oj)
    (below_top (below_top (at_top _ _))) tj
  obtain ⟨P,y,rfl⟩ := h.localRank
  obtain ⟨_,fr⟩ := h.truth
  have zero := p.rank.1 _ p.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have zv := p.stages.ordinals p.rank (at_top _ _) _ zero
  have atJ := (sym fr (y.trans h.height (at_top _ _)) (h.contains _ zv) d zm pr).mpr
    (nextIn.encode pw l s tj oj y w₀ e (t.exhibits pw l s tj oj a z₀ args hit) fw t)
  obtain ⟨_,_,_,h',d',_⟩ := r'.values p' l s (plusThree.ordinal ob)
    (below_top (below_top (at_top _ _))) tb
  obtain ⟨P',y',rfl⟩ := h'.localRank
  obtain ⟨_,fr'⟩ := h'.truth
  have atB := (sym fr' (y'.trans h'.height (at_top _ _)) (h'.contains _ zv) d' zm pr).mp atJ
  obtain ⟨b,g,pb,r₁⟩ := nextIn.decode p' l s t.1 tb ob y' lim w₀ e cells atB
  exact ⟨b,g,r₁.exhibits pb l s tb ob a z₀ args hit,r₁⟩

end IU13B2.Dyadic.InternalTree.Loom
