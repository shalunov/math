import B2LedgerShrink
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

/-- Data actually certified on the new letter. Both diagrams refer to
    the same word. The truncated diagram carries the stretch data. -/
def freshRecord (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A f n u v β κ N : V.obj) :=
  ∃ T U D H U' D' H' Z z,
    minusPair G a.H δ (V.ordered X f) τ W A β T U D H U' D' H' ∧
    jointMark V δ a.H H' a.ρ Z ∧ lawfulWidth V V.omega δ Z κ ∧
    namedClipping G a.H δ (V.ordered X f) (V.app W τ) T κ N ∧
    replyReads G a.H δ (V.ordered X f) κ β U D N ∧
    V.Map z V.omega (V.app a.H κ) ∧ entryArgs V z n u v ∧ V.atPair N c z ∧
    chosenStretch G a d (V.ordered X f) U' D' Z κ

theorem entryBack.record
    (h : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (l : Woodin V δ) (s : entrySymbol G c) (r : lengthRead V δ (V.app a₀.H δ) d)
    (q : minusMoves G a₀ d (V.ordered X f) τ W A β) (y : V.mem δ τ) (o : V.Ordinal τ)
    (w : levels V τ W) (pn : V.mem p V.omega) (a : a₀.ext.mem bb a₀.ext.omega) :
    ∃ e κ N, a₀.ext.mem bb e ∧
      recordHit a₀ d (V.ordered p (V.ordered n v)) κ N e ∧
      freshRecord G a₀ d c X τ W A f n u v β κ N := by
  obtain ⟨T,U,D,H,U',D',H',Z,pair,z,_⟩ := q
  have g {x y} := @rank_limit_closed_ordered V δ a₀.H x y a₀.levelsOk l.1.1.1
    (inaccessible_no_last_rank l.1)
  have k := a₀.levelsOk.trans l.1.1.1 (at_top _ _) _ (rank_omega_mem l.1 a₀.levelsOk)
  have tag := g (k _ pn) (g (k _ h.1) (rank_subset_mem a₀.levelsOk (k _ h.1) h.2.2.2.1))
  obtain ⟨_,_,b₁⟩ := pair.2.1.late (a₀ := a₀) l r tag z.small (V.app W τ) T
  obtain ⟨i,κ,N,lt,law,_,clip,hit⟩ := b₁ bb a
  have read := pair.2.2.1 _ _ law.1 clip
  obtain ⟨z',v',g'⟩ := h.arguments a₀.levelsOk l.1.1.1 law.2.1 law.1
  obtain ⟨E,e⟩ := pair.1.truth
  have m := o.1 _ y _ (l.1.1.1.1 _ l.1.2.1 _ V.laws.infinity.1.1)
  have z₀ := pair.1.contains _ (w.ordinals o (at_top _ _) _ m)
  have t : V.isTrans U := by
    obtain ⟨L,l',rfl⟩ := pair.1.localRank
    exact l'.trans pair.1.height (at_top _ _)
  have node := (s.read e t z₀ read v' g').mpr h.2.2.2.2.2.2.2.2
  exact ⟨_,κ,N,lt,hit,T,U,D,H,U',D',H',Z,z',pair,z,law,clip,read,v',g',node,
    law.stretch r pair.2.2.2.2.2.2 z⟩


end IU13B2.Dyadic.InternalTree.Loom
