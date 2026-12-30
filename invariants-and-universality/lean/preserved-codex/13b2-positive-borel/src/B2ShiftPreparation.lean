import B2ThirdMark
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

def shiftReady (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (X τ W A f α κ N P Z : V.obj) :=
  ∃ T U D H U' D' H' i, minusPair G a.H δ (V.ordered X f) τ W A α T U D H U' D' H' ∧
    namedClipping G a.H δ (V.ordered X f) (V.app W τ) T κ N ∧
    jointMark V δ a.H H' a.ρ Z ∧ V.mem i V.omega ∧
    (∀ x, V.atPair Z i x ↔ V.mem x P) ∧ lawfulWidth V V.omega δ Z κ

theorem entryBack.prepared (h : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (l : Woodin V δ) (s : entrySymbol G c) (r : lengthRead V δ (V.app a₀.H δ) d)
    (a : playBase G δ (V.ordered X f) τ W A)
    (o : V.Ordinal α) (y : V.mem τ α)
    (pn : V.mem p V.omega) (w : a₀.ext.mem bb a₀.ext.omega)
    (b : V.sub P (V.app a₀.H δ)) :
    ∃ e κ N Z, a₀.ext.mem bb e ∧
      recordHit a₀ d (V.ordered p (V.ordered n v)) κ N e ∧
      freshRecord G a₀ d c X τ W A f n u v α κ N ∧
      shiftReady G a₀ X τ W A f α κ N P Z := by
  obtain ⟨T,U,D,H,U',D',H',pair⟩ := a.minus l.1 a₀.levelsOk o y
  obtain ⟨Z,i,z,iw,k⟩ := jointMark.third l.1 a₀.levelsOk pair.2.2.2.2.2.2.bound a₀.rankMap b
  have g {x y} := @rank_limit_closed_ordered V δ a₀.H x y a₀.levelsOk l.1.1.1
    (inaccessible_no_last_rank l.1)
  have k₀ := a₀.levelsOk.trans l.1.1.1 (at_top _ _) _ (rank_omega_mem l.1 a₀.levelsOk)
  have tag := g (k₀ _ pn) (g (k₀ _ h.1) (rank_subset_mem a₀.levelsOk (k₀ _ h.1) h.2.2.2.1))
  obtain ⟨_,_,b₁⟩ := pair.2.1.late (a₀ := a₀) l r tag z.small (V.app W τ) T
  obtain ⟨e,κ,N,lt,law,_,clip,hit⟩ := b₁ bb w
  refine ⟨e,κ,N,Z,lt,hit,?_,_,_,_,_,_,_,_,i,pair,clip,z,iw,k,law⟩
  have read := pair.2.2.1 _ _ law.1 clip
  obtain ⟨z',v',g'⟩ := h.arguments a₀.levelsOk l.1.1.1 law.2.1 law.1
  obtain ⟨E,e₀⟩ := pair.1.truth
  have m := a.rank.1 _ a.large _ (l.1.1.1.1 _ l.1.2.1 _ V.laws.infinity.1.1)
  have z₀ := pair.1.contains _ (a.stages.ordinals a.rank (at_top _ _) _ m)
  have t : V.isTrans U := by
    obtain ⟨L,l',rfl⟩ := pair.1.localRank
    exact l'.trans pair.1.height (at_top _ _)
  exact ⟨_,_,_,_,_,_,_,_,z',pair,z,law,clip,read,v',g',
    (s.read e₀ t z₀ read v' g').mpr h.2.2.2.2.2.2.2.2,law.stretch r pair.2.2.2.2.2.2 z⟩

end IU13B2.Dyadic.InternalTree.Loom
