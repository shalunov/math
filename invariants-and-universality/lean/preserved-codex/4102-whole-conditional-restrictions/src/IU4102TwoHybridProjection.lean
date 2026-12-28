import IU4102UnequalStable
import IU4102HybridProjection
import IU4102HybridRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v l h V₀ V₁ W₀ W₁ e A M Y Y' d : V}

structure TwoHybridPair (w a X p u v l h V₀ V₁ W₀ W₁ : V) : Prop where
  left : HybridRead w a X p u v u l V₀ W₀
  right : HybridRead w a X p u v v h V₁ W₁

theorem TwoHybridPair.read (chart : PhysicalChart w a I z o N X p)
    (prod : StreamProduct w u v) (g : RawChart w X V₀ V₁)
    (mix : TwoHybridPair w a X p u v l h V₀ V₁ W₀ W₁)
    {q Y Z : V} (qy : val W₀ q Y) (qz : val W₁ q Z) :
    ∃ s r x y A B M T, val u q s ∧ val v q r ∧ val u r x ∧ val v r y ∧
      val V₀ s A ∧ val V₁ s B ∧ val p x M ∧ val p y T ∧
      RawBelow A Y l ∧ RawBelow B Z h ∧ RawAfter a M Y l ∧ RawAfter a T Z h := by
  have gq := (typed mix.left.1 qy).1
  obtain ⟨s,qs⟩ := total prod.fst gq
  obtain ⟨r,qr⟩ := total prod.snd gq
  obtain ⟨A,sa⟩ := total g.1 (typed prod.fst qs).2
  obtain ⟨B,sb⟩ := total g.2 (typed prod.fst qs).2
  obtain ⟨x,rx⟩ := total prod.fst (typed prod.snd qr).2
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.snd qr).2
  obtain ⟨M,xm⟩ := total chart.fn (typed prod.fst rx).2
  obtain ⟨T,yt⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨_,ay,my⟩ := (mix.left.2 _ _ _ _ _ _ _ qs qr rx sa xm).mp qy
  obtain ⟨_,bz,tz⟩ := (mix.right.2 _ _ _ _ _ _ _ qs qr ry sb yt).mp qz
  exact ⟨s,r,x,y,A,B,M,T,qs,qr,rx,ry,sa,sb,xm,yt,ay,bz,my,tz⟩

theorem TwoHybridPair.same (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (st : UnequalStable w I z o N X V₀ V₁ l h)
    (mix : TwoHybridPair w a X p u v l h V₀ V₁ W₀ W₁) :
    ∀ Y Z, (∃ q, val W₀ q Y ∧ val W₁ q Z) ↔ ∃ s, val V₀ s Y ∧ val V₁ s Z := by
  intro Y Z
  constructor
  · rintro ⟨q,qy,qz⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sa,sb,_,_,ay,bz,_⟩ :=
      mix.read chart prod st.graphs qy qz
    exact st.extend _ _ _ _ _ sa sb (typed mix.left.1 qy).2 (typed mix.right.1 qz).2 ay bz
  rintro ⟨s,sy,sz⟩
  obtain ⟨gs,yx⟩ := typed st.graphs.1 sy
  have zx := (typed st.graphs.2 sz).2
  obtain ⟨x,xy⟩ := chart.onto H hw num bank _ yx
  obtain ⟨y,yz⟩ := chart.onto H hw num bank _ zx
  obtain ⟨r,rx,ry⟩ := prod.pair _ _ (typed chart.fn xy).1 (typed chart.fn yz).1
  obtain ⟨q,qs,qr⟩ := prod.pair _ _ gs (typed prod.fst rx).1
  exact ⟨q,(mix.left.2 _ _ _ _ _ _ _ qs qr rx sy xy).mpr
    ⟨yx,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩,
    (mix.right.2 _ _ _ _ _ _ _ qs qr ry sz yz).mpr
      ⟨zx,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

#print axioms TwoHybridPair.same
end IU4102.Native
