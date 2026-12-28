import IU4102NativeCenterPrefix
import IU4102RawPrefixSplice
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W P A G K M C E Q X B F' R Y O I z o e N q p x Z k i j u v S' g
  c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ p₄ p₅ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

/-- Install the prefix of a single free physical stream in the three
diagrams. Every column at the split and above is left unchanged. -/
theorem TripleCore.reprefix (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tri : TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂)
    (wx : val p x Z) (free : FreeColumns w I z o x) :
    ∃ Y₀ Y₁ Y₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ Y₀ Y₁ Y₂ ∧
      RawBelow Z Y₀ k ∧ RawBelow Z Y₁ k ∧ RawBelow Z Y₂ k ∧
      RawAfter a D₀ Y₀ k ∧ RawAfter a D₁ Y₁ k ∧ RawAfter a D₂ Y₂ k := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have ok := ordMember trees.height ka
  have ni : i ∉ k := fun ik => noSelfMem H k (ok.1 i ik k (succMem ki))
  have nj : j ∉ k := fun jk => ni (ok.1 j jk i (succMem ij))
  have fresh := (chart.space Z).mp (typed chart.fn wx).2
  have splice (D : V) (dx : D ∈ X) :
      ∃ T, RawAddressData w a T ∧ RawBelow Z T k ∧ RawAfter a D T k ∧ ThroughRows k i j D T := by
    have raw := (chart.space _).mp dx
    obtain ⟨T,rt,read⟩ := actualRawPrefixSplice (u := k) H fresh raw
    have out : RawAfter a D T k := fun l la lk f => (rawSpliceTail read l la lk f).symm
    refine ⟨T,rt,fun l lk f => (rawSplicePrefix read l (trees.height.1 _ ka _ lk) lk f).symm,out,?_⟩
    intro l active f
    by_cases la : l ∈ a
    · apply out l la _ f
      rcases active with rfl|rfl|rfl
      · exact noSelfMem H _
      · exact ni
      exact nj
    exact iff_of_false (fun h => la (typed raw.family h).1) (fun h => la (typed rt.family h).1)
  obtain ⟨Y₀,raw₀,pre₀,out₀,rows₀⟩ := splice _ tri.seed.in₀
  obtain ⟨Y₁,raw₁,pre₁,out₁,rows₁⟩ := splice _ tri.seed.in₁
  have pre : RawBelow Y₀ Y₁ k := fun l lk f => (pre₀ l lk f).symm.trans (pre₁ l lk f)
  obtain ⟨Y₂,new,out₂⟩ := tri.moveCenterToCommonPrefix H trees data lad tw num bank chart mask pair'
    ki ij ia pat raw₀ raw₁ rows₀ rows₁ pre wx free pre₀
  exact ⟨Y₀,Y₁,Y₂,new,pre₀,pre₁,fun l lk f => (pre₀ l lk f).trans (new.seed.left.1 l lk f),
    out₀,out₁,out₂⟩

#print axioms TripleCore.reprefix
end IU4102.Native
