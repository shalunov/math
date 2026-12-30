import B2EntryBack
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

def activeOffer (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X f n u v β c : V.obj) :=
  ∀ h, V.mem h δ → ∃ κ N R R' U D U' D' Z F z, V.mem h κ ∧ V.mem κ δ ∧ V.Card κ ∧
    V.mem N (V.app a.H δ) ∧ V.mem R (V.app a.H δ) ∧ V.mem R' (V.app a.H δ) ∧
    V.Map z V.omega (V.app a.H κ) ∧ entryArgs V z n u v ∧ V.atPair N c z ∧
    replyReads G a.H δ (V.ordered X f) κ β U D N ∧
    readsType G δ a.H (V.ordered X f) U D κ R ∧
    readsType G δ a.H (V.ordered X f) U' D' κ R' ∧
    ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L P I, moveSystem a Z κ θ d L ∧
      issuerRun a d L P I ∧ readsRun G a (V.ordered X f) U' D' Z κ θ F R' P I ∧
      ∀ B ξ P' Q', projectionWitness (levyPresentation V δ) B ξ P' Q' →
        localSigns a d L P I B ξ P' Q' ∧ (¬won V B → policySplit a d L P I ξ P' Q')

theorem entryBack.offer (h : entryBack a₀.emb ξ X x' y' n' f' n u v f)
    (l : Inaccessible V δ) (s : entrySymbol G c)
    (q : minusMoves G a₀ d (V.ordered X f) τ W A β) (y : V.mem δ τ) (o : V.Ordinal τ)
    (w : levels V τ W) :
    activeOffer G a₀ d X f n u v β c := by
  obtain ⟨T,U,D,H,U',D',H',Z,p,_,j₀⟩ := q
  have p₀ := p.1
  obtain ⟨E,e⟩ := p₀.truth
  have m := o.1 _ y _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have z₀ := p₀.contains _ (w.ordinals o (at_top _ _) _ m)
  have t : V.isTrans U := by
    obtain ⟨L,l',rfl⟩ := p₀.localRank
    exact l'.trans p₀.height (at_top _ _)
  intro r u'
  obtain ⟨g,m₀,x⟩ : ∃ g, V.mem g δ ∧ V.sub V.omega g ∧ V.sub r g := by
    rcases ord_compare V.omega_ord (ord_mem l.1.1 u') with a|a
    · exact ⟨_,l.2.1,fun _ p => p,a⟩
    exact ⟨_,u',(ord_mem l.1.1 u').1 _ a,fun _ p => p⟩
  obtain ⟨κ,F,R,R',N,gk,k,b,_,r₀,r',n₀,i,i',_,read,a⟩ := j₀ g m₀
  have above {x} (ox : V.Ordinal x) (le : V.sub x g) : V.mem x κ := by
    rcases ord_trichotomy_native ox (ord_mem (ord_mem l.1.1 k) gk) with eq|eq|eq
    · exact eq.symm ▸ gk
    · exact (ord_mem l.1.1 k).1 _ gk _ eq
    exact (InternalTree.not_self (le _ eq)).elim
  obtain ⟨z,m,g'⟩ := h.arguments a₀.levelsOk l.1.1 (above V.omega_ord x.1) k
  have node := (s.read e t z₀ read m g').mpr h.2.2.2.2.2.2.2.2
  refine ⟨κ,N,R,R',U,D,U',D',Z,F,z,above (ord_mem l.1.1 u') x.2,
    k,b,n₀,r₀,r',m,g',node,read,i,i',?_⟩
  intro θ θ₀ δθ
  obtain ⟨L,P,I,sys,run,_,_,r₁,q₁⟩ := a _ θ₀ δθ
  exact ⟨L,P,I,sys,run,r₁,q₁⟩


end IU13B2.Dyadic.InternalTree.Loom
