import IU4102TwoHybridOpen
import IU4102PairImage
import IU4102TwoReadyTriangle
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v l h V₀ V₁ W₀ W₁ e D L W D₀ D₁ : V}

/-- Pass the original tests after retaining literal prefixes and
installing arbitrary generic high tails. The two tails may be distinct. -/
theorem UnequalStable.tailTests (H : ZF V) (hw : omega w) (ha : ord a) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (la : le l a) (hb : le h a) (st : UnequalStable w I z o N X V₀ V₁ l h) (tests : RealTests w D) :
    ∃ F₀, RealTests w F₀ ∧ ∀ s Y Z, val V₀ s Y → val V₁ s Z →
      Passes w F₀ s → TwoTailReady w a X p u v l h V₀ V₁ D Y Z := by
  obtain ⟨W₀,left⟩ := hybridRead H ha chart prod prod.fst la st.graphs.1
  obtain ⟨W₁,right⟩ := hybridRead H ha chart prod prod.snd hb st.graphs.2
  have mix : TwoHybridPair w a X p u v l h V₀ V₁ W₀ W₁ := ⟨left,right⟩
  have op := mix.openChart H hw ha num bank chart prod la hb st
  have same := mix.same H hw num bank chart prod st
  obtain ⟨G,tg,hit⟩ := op.image H hw ad num bank chart prod st.toOpenPair same tests
  obtain ⟨F₀,tf,good⟩ := prod.sections H hw ad tg
  refine ⟨F₀,tf,?_⟩
  intro s Y Z sy sz ok
  have gs := (typed st.graphs.1 sy).1
  obtain ⟨T,tt,section'⟩ := good s gs ok
  refine ⟨T,tt,?_⟩
  intro r x y M N A B pr rx ry xm yn ax bx ay bz ma nb
  obtain ⟨q,qs,qr⟩ := prod.pair _ _ gs (typed prod.fst rx).1
  have qa := (left.2 _ _ _ _ _ _ _ qs qr rx sy xm).mpr ⟨ax,ay,ma⟩
  have qb := (right.2 _ _ _ _ _ _ _ qs qr ry sz yn).mpr ⟨bx,bz,nb⟩
  obtain ⟨t,pt,ta,tb⟩ := hit q A B qa qb ((section' _ _ qs qr).mp pr)
  exact ⟨t,(typed st.graphs.1 ta).1,pt,ta,tb⟩

/-- Meet a pair test through the real prefix below l. A single full
tree action on either side must already transport every protected row. -/
def TwoMeetsBelow (w a L W l h V₀ V₁ D D₀ D₁ : V) : Prop :=
  ∃ s Y Z A B, Passes w D s ∧ val V₀ s A ∧ val V₁ s B ∧
    Reindexed w a L W D₀ Y ∧ Reindexed w a L W D₁ Z ∧ RawBelow Y A l ∧ RawBelow Z B h

theorem UnequalStable.tailPreparation (H : ZF V) (hw : omega w) (ha : ord a) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (la : le l a) (hb : le h a) (st : UnequalStable w I z o N X V₀ V₁ l h) (tests : RealTests w D) :
    ∃ F₀, RealTests w F₀ ∧ ∀ D₀ D₁,
      TwoMeetsBelow w a L W l h V₀ V₁ F₀ D₀ D₁ → TwoReadyEdge w a L W X p u v l h V₀ V₁ D D₀ D₁ := by
  obtain ⟨F₀,tf,get⟩ := st.tailTests H hw ha ad num bank chart prod la hb tests
  refine ⟨F₀,tf,?_⟩
  rintro D₀ D₁ ⟨s,Y,Z,A,B,ps,sa,sb,⟨U,uy⟩,⟨U',uz⟩,low,low'⟩
  exact ⟨U,U',Y,Z,A,B,uy,uz,(typed st.graphs.1 sa).2,(typed st.graphs.2 sb).2,
    low,low',get s A B sa sb ps⟩

#print axioms UnequalStable.tailTests
#print axioms UnequalStable.tailPreparation
end IU4102.Native
