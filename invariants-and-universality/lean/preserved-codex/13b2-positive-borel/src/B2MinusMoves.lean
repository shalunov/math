import B2PlayMinus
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ}

def minusMoves (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d X τ W A β : V.obj) :=
  ∃ T U D H U' D' H' Z, minusPair G a.H δ X τ W A β T U D H U' D' H' ∧
    jointMark V δ a.H H' a.ρ Z ∧
    ∀ u, V.mem u δ → ∃ κ F R R' N, V.mem u κ ∧ V.mem κ δ ∧ V.Card κ ∧
      typeStage V δ a.H H' a.ρ κ F R' ∧ V.mem R (V.app a.H δ) ∧ V.mem R' (V.app a.H δ) ∧
      V.mem N (V.app a.H δ) ∧ readsType G δ a.H X U D κ R ∧ readsType G δ a.H X U' D' κ R' ∧
      namedClipping G a.H δ X (V.app W τ) T κ N ∧ replyReads G a.H δ X κ β U D N ∧
      ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L P I, moveSystem a Z κ θ d L ∧
        issuerRun a d L P I ∧ a.ext.app P a.ext.empty = a.emb.j κ ∧
        stableOffers a.ext (a.emb.j L) a.F P I (a.emb.j d) ∧
        readsRun G a X U' D' Z κ θ F R' P I ∧
        ∀ B ξ P' Q', projectionWitness (levyPresentation V δ) B ξ P' Q' →
          localSigns a d L P I B ξ P' Q' ∧ (¬won V B → policySplit a d L P I ξ P' Q')

theorem playBase.stretch (h : playBase G δ X τ W A)
    (l : Inaccessible V δ) (q : cofinalSystems a₀ d) (o : V.Ordinal β) (m : V.mem τ β) :
    minusMoves G a₀ d X τ W A β := by
  obtain ⟨T,U,D,H,U',D',H',p⟩ := h.minus l a₀.levelsOk o m
  have t := p.2.1
  have r := p.2.2.1
  have t' := p.2.2.2.2.2.2
  obtain ⟨Z,z⟩ := jointMark.make l a₀.levelsOk t'.bound a₀.rankMap
  refine ⟨T,U,D,H,U',D',H',Z,p,z,?_⟩
  intro u v
  obtain ⟨κ,e,k,b,w⟩ := q _ _ z.small v
  obtain ⟨R,y,c,_⟩ := t.local_type k
  obtain ⟨R',y',c',_⟩ := t'.local_type k
  obtain ⟨F,s⟩ := typeStage.make l a₀.levelsOk k a₀.rankMap c' y'
  obtain ⟨N,n,f⟩ := t.clip k (V.app W τ) T
  refine ⟨κ,F,R,R',N,e,k,b,s,y,y',n,t.reads k (fun _ _ _ _ =>
    (c.2 _ _).trans ⟨And.right,fun a => ⟨.inr rfl,a⟩⟩),
    t'.reads k (fun _ _ _ _ => (c'.2 _ _).trans ⟨And.right,fun a => ⟨.inr rfl,a⟩⟩),
    f,r _ _ k f,?_⟩
  intro θ g j₀
  obtain ⟨L,sys⟩ := w θ g j₀
  obtain ⟨P,I,run,start⟩ := sys.starts
  exact ⟨L,P,I,sys,run,start,run.stable_all sys,run.types sys t' z s,
    fun _ _ _ _ pr => ⟨run.local_signs sys pr,run.policy_split sys pr⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
