import IU4102FrozenSpread
import IU4102LockedStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

def FrozenSection (w i c l V₀ V₁ D A B : V) : Prop :=
  ∀ t Y Z d, val V₀ t Y → val V₁ t Z → Frozen w i c l A B Y Z → d ∈ w →
    ∃ r Y' Z', val V₀ r Y' ∧ val V₁ r Z' ∧ SameWord t r d ∧
      Passes w D r ∧ Frozen w i c l A B Y' Z'

theorem OpenTypedChart.frozenSections (H : ZF V) (hw : omega w) (ha : ord a)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂) (tests : RealTests w D) :
    ∃ G, RealTests w G ∧ ∀ s A B, val V₀ s A → val V₁ s B → Passes w G s →
      FrozenSection w i c₀ l V₀ V₁ D A B := by
  obtain ⟨P,spec⟩ := frozenCodes H w i c₀ l u v V₀ V₁
  have closed := spec.closed H hw num bank chart prod full ki ia
  have left := spec.spread H ha bank chart prod full ki ij jl ia mid
  have right := spec.swap.spread H ha bank chart prod.swap full ki ij jl ia mid
  have live : ∃ r, r ∈ P := by
    obtain ⟨s,gs,_⟩ := passRealTests H hw ad tests
    obtain ⟨A,sa⟩ := total full.graphs.1 gs
    obtain ⟨B,sb⟩ := total full.graphs.2 gs
    obtain ⟨r,rs,rt⟩ := prod.pair s s gs gs
    exact ⟨r,(spec _).mpr ⟨(typed prod.fst rs).1,s,s,A,B,A,B,rs,rt,sa,sb,sa,sb,
      fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
  obtain ⟨G,tg,sec'⟩ := prod.fibres H hw ad closed live left right tests
  refine ⟨G,tg,?_⟩
  intro s A B sa sb ps t Y Z d ty tz lock dw
  obtain ⟨r,rs,rt⟩ := prod.pair s t (typed full.graphs.1 sa).1 (typed full.graphs.1 ty).1
  have rp := (spec _).mpr ⟨(typed prod.fst rs).1,s,t,A,B,Y,Z,rs,rt,sa,sb,ty,tz,lock⟩
  obtain ⟨q,t',qp,qs,qt,word,hit⟩ := sec' _ ps _ _ _ rp rs rt dw
  obtain ⟨_,_,_,_,_,Y',Z',qs',qt',sa',sb',ty',tz',lock'⟩ := (spec _).mp qp
  cases unique prod.fst qs' qs
  cases unique prod.snd qt' qt
  cases unique full.graphs.1 sa' sa
  cases unique full.graphs.2 sb' sb
  exact ⟨_,Y',Z',ty',tz',word,hit,lock'⟩

#print axioms OpenTypedChart.frozenSections
end IU4102.Native
