import B2RivalExposure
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

theorem lowerIn.encode
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (v : rowLimit V γ H)
    (lim : ∀ x, V.mem x τ → V.mem (V.succ x) τ)
    (ob : V.mem β γ) (q : V.mem τ β) (nd : V.mem ν δ)
    (t : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν N β (plusThree V β))
    (w : ∀ z, V.mem z E ↔ V.Map z V.omega (V.app L ν))
    (e : ∀ c z, V.mem c G.C → V.mem z E → (V.atPair N c z ↔ V.atPair R c z))
    (high : V.mem γ j) (oj : V.Ordinal j) (u : levels V (V.succ j) P) :
    lowerIn G (V.app P (V.succ j)) j (V.ordered X f) δ ν E R := by
  have a := v.next _ ob
  have b := v.next _ a
  have y : V.mem (plusThree V β) γ := v.next _ b
  have d := v.next _ y
  have o := ord_mem v.ord y
  have b₀ : V.mem β (plusThree V β) := below_top (below_top (at_top _ _))
  obtain ⟨U,D,_,r,k,_⟩ := t.values p l s o b₀ q
  obtain ⟨E₀,fr⟩ := r.truth
  obtain ⟨J,_,_,S',_,_,j₀,c⟩ := sharp_actual_em_literal_frame_rows G U V.empty
  have read := k.changeTruth fr c
  obtain ⟨W',h',eq⟩ := r.localRank
  obtain ⟨Y,y₁,y₂,mp⟩ := v.localGraph y h'
  have tu := o.1 _ b₀ _ q
  have vu := v.ord.1 _ ob _ q
  have uu : V.mem U (V.app H γ) := by
    rw [eq,← v.levelsOk.agree h' v.ord (below_top y) (at_top _ _)]
    exact column_level v.levelsOk y
  have sub : V.sub (V.app L ν) U := by
    have δy := o.1 _ tu _ p.large
    rw [eq,← h'.agree s o (below_top δy) (below_top nd)]
    exact h'.mono o (at_top _ _) (o.1 _ δy _ nd)
  have big : V.sub (V.app H γ) (V.app P (V.succ j)) := by
    rw [← u.agree v.levelsOk (ordinal_succ_native oj) (below_top (below_top high)) (at_top _ _)]
    exact u.mono (ordinal_succ_native oj) (at_top _ _) (below_top high)
  have small := v.frame uu j₀
  have z := v.levelsOk.ordinals v.ord (at_top _ _)
  have dt : V.atPair W' τ (V.app W τ) := by
    rw [← h'.agree p.stages o (below_top tu) (at_top _ _)]
    exact (mp.2 _ (below_top tu)).2
  refine ⟨β,big _ (z _ ob),_,big _ (z _ a),_,big _ (z _ b),_,big _ (z _ y),_,big _ (z _ d),
    Y,big _ y₁,W',big _ y₂,U,big _ uu,τ,big _ (z _ vu),_,big _ ?_,J,big _ small.1,S',big _ small.2,
    rfl,rfl,rfl,rfl,oj.1 _ high _ y,rowLevels.make _ o h' mp,?_,
    ⟨q,p.large,fun _ x' => ⟨_,lim _ x',rfl⟩,dt,p.parameter⟩,
    savedRows.ofFull c.env c.step,rowDisplay.make read sub c.env w e⟩
  · exact v.levelsOk.trans v.ord (at_top _ _) _ y₁ _ (pair_domain mp dt).2
  rw [eq]
  exact (mp.2 _ (at_top _ _)).2


end IU13B2.Dyadic.InternalTree.Loom
