import B2SelectedWidth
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {x' y' n' f' : a₀.ext.obj}

def lateNode (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X c f n u v β τ W A : V.obj) :=
  ∀ p, V.mem p (V.app a.H δ) →
    ∃ T U D H U' D' H' Z F,
      minusPair G a.H δ (V.ordered X f) τ W A β T U D H U' D' H' ∧
      jointMark V δ a.H H' a.ρ Z ∧
      actualRoster G a Z (V.app W τ) T (V.ordered X f) p F ∧
      ∀ b, a.ext.mem b a.ext.omega → ∃ i κ N z, a.ext.mem b i ∧
        recordHit a d p κ N i ∧ lawfulWidth V V.omega δ Z κ ∧ V.mem N (V.app a.H δ) ∧
        V.Map z V.omega (V.app a.H κ) ∧ entryArgs V z n u v ∧ V.atPair N c z ∧
        replyReads G a.H δ (V.ordered X f) κ β U D N ∧
        chosenStretch G a d (V.ordered X f) U' D' Z κ

theorem entryBack.late (h : entryBack a₀.emb ξ X x' y' n' f' n u v f)
    (l : Woodin V δ) (s : entrySymbol G c) (r : lengthRead V δ (V.app a₀.H δ) d)
    (q : minusMoves G a₀ d (V.ordered X f) τ W A β) (y : V.mem δ τ) (o : V.Ordinal τ)
    (w : levels V τ W) :
    lateNode G a₀ d X c f n u v β τ W A := by
  obtain ⟨T,U,D,H,U',D',H',Z,p,z,_⟩ := q
  have p₀ := p.1
  obtain ⟨E,e⟩ := p₀.truth
  have m := o.1 _ y _ (l.1.1.1.1 _ l.1.2.1 _ V.laws.infinity.1.1)
  have z₀ := p₀.contains _ (w.ordinals o (at_top _ _) _ m)
  have t : V.isTrans U := by
    obtain ⟨L,l',rfl⟩ := p₀.localRank
    exact l'.trans p₀.height (at_top _ _)
  intro tag tagOk
  obtain ⟨F,a,b⟩ := p.2.1.late (a₀ := a₀) l r tagOk z.small (V.app W τ) T
  refine ⟨T,U,D,H,U',D',H',Z,F,p,z,a,?_⟩
  intro bound f'
  obtain ⟨i,κ,N,g,k,m₀,j,hit⟩ := b bound f'
  have read := p.2.2.1 _ _ k.1 j
  obtain ⟨z',v',g'⟩ := h.arguments a₀.levelsOk l.1.1.1 k.2.1 k.1
  have node := (s.read e t z₀ read v' g').mpr h.2.2.2.2.2.2.2.2
  exact ⟨i,κ,N,z',g,hit,k,m₀,v',g',node,read,k.stretch r p.2.2.2.2.2.2 z⟩


end IU13B2.Dyadic.InternalTree.Loom
