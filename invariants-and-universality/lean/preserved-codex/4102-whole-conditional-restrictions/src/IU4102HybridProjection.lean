import IU4102PrefixStable
import IU4102HybridRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v l V₀ V₁ W₀ W₁ e A M Y Y' d : V}

structure HybridPair (w a X p u v l V₀ V₁ W₀ W₁ : V) : Prop where
  left : HybridRead w a X p u v u l V₀ W₀
  right : HybridRead w a X p u v v l V₁ W₁

theorem HybridPair.read (chart : PhysicalChart w a I z o N X p)
    (prod : StreamProduct w u v) (g : RawChart w X V₀ V₁)
    (mix : HybridPair w a X p u v l V₀ V₁ W₀ W₁)
    {q Y Z : V} (qy : val W₀ q Y) (qz : val W₁ q Z) :
    ∃ s r x y A B M T, val u q s ∧ val v q r ∧ val u r x ∧ val v r y ∧
      val V₀ s A ∧ val V₁ s B ∧ val p x M ∧ val p y T ∧
      RawBelow A Y l ∧ RawBelow B Z l ∧ RawAfter a M Y l ∧ RawAfter a T Z l := by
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

theorem HybridPair.same (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (st : PrefixStable w I z o N X V₀ V₁ l)
    (mix : HybridPair w a X p u v l V₀ V₁ W₀ W₁) :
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

theorem PhysicalChart.splitNear (H : ZF V) (ha : ord a)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (la : le l a) (ax : A ∈ X) (mx : M ∈ X) (yx : Y' ∈ X)
    (low : RawBelow A Y l) (high : RawAfter a M Y l) (near : Near w I z o N d Y Y') :
    ∃ A' M', A' ∈ X ∧ M' ∈ X ∧ RawBelow A' Y' l ∧ RawAfter a M' Y' l ∧
      Near w I z o N d A A' ∧ Near w I z o N d M M' := by
  obtain ⟨A',ax',p₁,t₁⟩ := chart.highSplice H ha la yx ax
  obtain ⟨M',mx',p₂,t₂⟩ := chart.highSplice H ha la mx yx
  have refl : ∀ D, D ∈ X → Near w I z o N d D D := by
    intro D dx _ _ _ _ _ _ _ _ mu mv
    cases ((chart.space _).mp dx).cellUnique mu mv
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  have under : RawBelow Y A l := fun _ h f => (low _ h f).symm
  have above : RawAfter a Y M l := fun _ h n f => (high _ h n f).symm
  exact ⟨A',M',ax',mx',fun _ h f => (p₁ _ h f).symm,fun _ h n f => (t₂ _ h n f).symm,
    chart.hybridNear H bank ax ax' under (fun _ _ _ _ => Iff.rfl) p₁ t₁ near (refl _ ax),
    chart.hybridNear H bank mx mx' (fun _ _ _ => Iff.rfl) above p₂ t₂ (refl _ mx) near⟩

#print axioms HybridPair.same
#print axioms PhysicalChart.splitNear
end IU4102.Native
