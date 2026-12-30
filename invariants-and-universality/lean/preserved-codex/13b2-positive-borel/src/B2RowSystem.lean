import B2RowRealize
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

variable {G : SharpEMDecoder V} {b' : V.obj} {a₀ : actualAlphabet V δ}

def cofinalSystems (a : actualAlphabet V δ) (d : V.obj) :=
  ∀ Z b, V.sub Z (V.app a.H δ) → V.mem b δ → ∃ κ, V.mem b κ ∧ V.mem κ δ ∧ V.Card κ ∧
    ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L, moveSystem a Z κ θ d L

def rowSystem (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X γ H A j i b b' : V.obj) :=
  ∃ T U D U' D' Y Z,
    playRow V G.C A (V.app H γ) j b U D T ∧ playRow V G.C A (V.app H γ) i b' U' D' T ∧
    matchTruth V G.C (V.app H γ) j i U D U' D' ∧
    typeDiagram G δ a.H X U D Y ∧ jointMark V δ a.H Y a.ρ Z ∧
    ∀ u, V.mem u δ → ∃ κ F R N, V.mem u κ ∧ V.mem κ δ ∧ V.Card κ ∧
      typeStage V δ a.H Y a.ρ κ F R ∧ V.mem R (V.app a.H δ) ∧ V.mem N (V.app a.H δ) ∧
      readsType G δ a.H X U D κ R ∧ namedClipping G a.H δ X (V.app H γ) T κ N ∧
      namedReads G a.H δ X κ j i U D U' D' N ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L P I, moveSystem a Z κ θ d L ∧
        issuerRun a d L P I ∧ a.ext.app P a.ext.empty = a.emb.j κ ∧
        stableOffers a.ext (a.emb.j L) a.F P I (a.emb.j d) ∧
        readsRun G a X U D Z κ θ F R P I ∧
        ∀ B ξ P' Q', projectionWitness (levyPresentation V δ) B ξ P' Q' →
          localSigns a d L P I B ξ P' Q' ∧ (¬won V B → policySplit a d L P I ξ P' Q')

theorem originalPair.system (p : originalPair G δ X γ H A j i)
    (a : Inaccessible V δ) (q : cofinalSystems a₀ d)
    (r : alignedRows V G.C A (V.app H γ) j i b b') :
    rowSystem G a₀ d X γ H A j i b b' := by
  obtain ⟨T,U,D,U',D',l,m,t⟩ := r
  obtain ⟨Y,g⟩ := p.diagram a a₀.levelsOk l
  obtain ⟨Z,z⟩ := jointMark.make a a₀.levelsOk g.bound a₀.rankMap
  refine ⟨T,U,D,U',D',Y,Z,l,m,t,g,z,?_⟩
  intro u v
  obtain ⟨κ,e,k,o,w⟩ := q _ _ z.small v
  obtain ⟨R,h,c,_⟩ := g.local_type k
  obtain ⟨F,s⟩ := typeStage.make a a₀.levelsOk k a₀.rankMap c h
  obtain ⟨N,n,y⟩ := g.clip k (V.app H γ) T
  refine ⟨κ,F,R,N,e,k,o,s,h,n,g.reads k (fun c' z' _ _ =>
    (c.2 _ _).trans ⟨And.right,fun v' => ⟨.inr rfl,v'⟩⟩),y,p.realize a a₀.levelsOk k l m y,?_⟩
  intro θ f j₀
  obtain ⟨L,sys⟩ := w θ f j₀
  obtain ⟨P,I,run,start⟩ := sys.starts
  exact ⟨L,P,I,sys,run,start,run.stable_all sys,run.types sys g z s,
    fun _ _ _ _ pr => ⟨run.local_signs sys pr,run.policy_split sys pr⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
