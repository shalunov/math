import B2NodeLate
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

def taggedNode (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d X c f n u v β τ W A : V.obj) (n' : a.ext.obj) :=
  ∀ e b, a.ext.mem e a.ext.omega → a.ext.mem b a.ext.omega →
    ∃ i κ N z U D U' D' T H H' Z,
      a.ext.mem i a.ext.omega ∧ a.ext.mem e i ∧ a.ext.mem b i ∧
      a.ext.app a.F i = a.ext.ordered (a.emb.j κ)
        (a.ext.ordered (a.ext.ordered e (a.ext.ordered n' (a.emb.j v))) (a.emb.j N)) ∧
      a.ext.app (a.emb.j d) (a.ext.app a.F i) = a.emb.j κ ∧
      (∀ j, a.ext.mem j i → a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app a.F j)) (a.emb.j κ)) ∧
      V.mem N (V.app a.H δ) ∧ V.Map z V.omega (V.app a.H κ) ∧
      entryArgs V z n u v ∧ V.atPair N c z ∧
      minusPair G a.H δ (V.ordered X f) τ W A β T U D H U' D' H' ∧
      replyReads G a.H δ (V.ordered X f) κ β U D N ∧
      jointMark V δ a.H H' a.ρ Z ∧ lawfulWidth V V.omega δ Z κ ∧
      chosenStretch G a d (V.ordered X f) U' D' Z κ

theorem lateNode.tag (h : entryBack a₀.emb ξ X x' y' n' f' n u v f)
    (l : Inaccessible V δ) (q : lateNode G a₀ d X c f n u v β τ W A) :
    taggedNode G a₀ d X c f n u v β τ W A n' := by
  intro e b m t
  obtain ⟨b',m',n₁,n₂⟩ := laterWindow m t
  rw [← a₀.emb.natural] at m
  obtain ⟨j,j₀,rfl⟩ := (a₀.emb.members _ _).mp m
  have p {x y} := @rank_limit_closed_ordered V δ a₀.H x y a₀.levelsOk l.1.1
    (inaccessible_no_last_rank l)
  have k := a₀.levelsOk.trans l.1.1 (at_top _ _) _ (rank_omega_mem l a₀.levelsOk)
  have w := p (k _ j₀) (p (k _ h.1) (rank_subset_mem a₀.levelsOk (k _ h.1) h.2.2.2.1))
  obtain ⟨T,U,D,H,U',D',H',Z,_,pair,z,_,r⟩ := q _ w
  obtain ⟨i,κ,N,a,g,hit,o,small,x,arg,bit,y,s⟩ := r _ m'
  refine ⟨i,κ,N,a,U,D,U',D',T,H,H',Z,hit.1,(ord_mem a₀.ext.omega_ord hit.1).1 _ g _ n₁,
    (ord_mem a₀.ext.omega_ord hit.1).1 _ g _ n₂,?_,hit.2.2.1,hit.2.2.2,
    small,x,arg,bit,pair,y,z,o,s⟩
  rw [hit.2.1,a₀.emb.ordered,a₀.emb.ordered,a₀.emb.ordered,a₀.emb.ordered,h.2.2.2.2.1]


end IU13B2.Dyadic.InternalTree.Loom
