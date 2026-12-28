import IU4102ClosedCoupling
import IU4102DenseCoupling
import IU4102SpreadCoupling
import IU4102RelativeImage
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ D P u v r x s A Y Z d T : V}
variable {e : V}

theorem DenseOverSplit.residualLower (H : ZF V) (hw : omega w) (ha : ord a) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (dx : D₀ ∈ X) (tx : D₂ ∈ X)
    (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (tests : RealTests w D) (dense : DenseOverSplit w k V₀ V₁ D D₀ D₂) :
    ∃ T, RealTests w T ∧ ∀ x A, val p x A → Passes w T x →
      ∃ s Y Z, maps s w w ∧ Passes w D s ∧ val V₀ s Y ∧ val V₁ s Z ∧
        RawBelow A Y k ∧ RawBelow A Z k ∧ SameSplit k D₀ Y ∧ SameSplit k D₂ Z := by
  obtain ⟨P,pc⟩ := prefixCoupling H w u v p k V₀ V₁ D₀ D₂
  have closed := pc.closed H hw ha num bank prod chart full ka dx tx
  have cover := pc.cover H hw ha prod chart full ka ki ij dx tx pair'
  have spread := pc.spread H hw ha num bank prod chart full ka ki ij
  have enough := pc.enough H hw ha num bank prod chart full ka dense
  obtain ⟨T,tt,get⟩ := prod.relativeImage H hw ad closed cover spread enough tests
  refine ⟨T,tt,?_⟩
  intro x A xa px
  obtain ⟨r,s,rp,rx,rs,ps⟩ := get x (typed chart.fn xa).1 px
  have gs := (typed prod.snd rs).2
  obtain ⟨Y,sy⟩ := total full.graphs.1 gs
  obtain ⟨Z,sz⟩ := total full.graphs.2 gs
  obtain ⟨pre,one,two⟩ := pc.read prod chart full.graphs rp rx rs xa sy sz
  have low := ((full.exactRange _ _).mp ⟨s,sy,sz⟩).2.2.1
  exact ⟨s,Y,Z,gs,ps,sy,sz,pre,fun l lk f => (pre l lk f).trans (low l lk f),one,two⟩

#print axioms DenseOverSplit.residualLower
end IU4102.Native
