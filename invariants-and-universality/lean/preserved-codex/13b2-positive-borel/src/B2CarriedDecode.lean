import B2CarriedLetters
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


theorem rankFragment.requested
    (p₀ : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ) (s : levels V δ H)
    (lim : firstArenaRank V X δ τ) (u₀ : V.sub (V.app H δ) D) (tr : V.isTrans D)
    (tb : V.mem τ β) (ob : V.Ordinal β) (c₀ : entrySymbol G c) (c₁ : nextSymbol G Z₂)
    (r : rankFragment V V.omega V.empty δ H G.C (V.app W τ) A X f μ Y β (plusThree V β))
    (request : letterRequest V D (readKit G) c m ν p k n u v N χ z)
    (lt : V.mem χ μ) (hit : V.atPair Y Z₂ z) :
    V.mem m (V.app H δ) ∧ ∃ w, V.sub f w ∧
      V.mem (V.ordered k (V.ordered u (V.ordered v w))) X ∧
      rankFragment V V.omega V.empty δ H G.C (V.app W τ) A X w ν N β (V.succ β) := by
  have cd := l.1.1.1 _ r.1 _ lt
  obtain ⟨prop,cell,C,_,level,m₀⟩ := request
  rw [level.agrees tr (fun _ w => u₀ _ (s.mono l.1.1 (at_top _ _) cd _ w)) s l.1.1 cd] at m₀
  refine ⟨s.mono l.1.1 (at_top _ _) cd _ m₀,?_⟩
  obtain ⟨nc,_,zm,J,params,stock⟩ := cell.read l s cd u₀ tr
  obtain ⟨_,_,_,_,_,⟨A₁,_,row,read⟩,x,_,y,args⟩ := prop
  have nd := l.1.1.1 _ cd _ nc
  rw [row.agrees tr (fun _ w => u₀ _ (s.mono l.1.1 (at_top _ _) nd _ w)) s l.1.1 nd] at read
  obtain ⟨_,_,_,h',d',_⟩ := r.values p₀ l s (plusThree.ordinal ob)
    (below_top (below_top (at_top _ _))) tb
  obtain ⟨P',y',rfl⟩ := h'.localRank
  obtain ⟨_,fr'⟩ := h'.truth
  have zero := p₀.rank.1 _ p₀.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have zv := p₀.stages.ordinals p₀.rank (at_top _ _) _ zero
  have sz := fixedMapUp (s.mono l.1.1 (below_top r.1) lt) zm
  have atB := (c₁.2 fr' (y'.trans h'.height (at_top _ _)) (h'.contains _ zv) d' sz params).mp hit
  obtain ⟨w,h,pw,fr⟩ := nextIn.decode p₀ l s nd tb ob y' lim stock (fun _ _ _ _ => Iff.rfl) read atB
  exact ⟨w,h,fr.exhibits pw l s tb ob c₀ (read _ _ y).2 args y,fr⟩

end IU13B2.Dyadic.InternalTree.Loom
