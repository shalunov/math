import IU4102FreeWing
import IU4102CopiedPayload
import IU4102PrivatePaths
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j l c₃ p₂ q₂ e₂ f r t : V}
variable {priv₀ local₀ : Prop}

/-- One test on the physical tape suffices for every replacement of
its lower prefix. The free links are read from the original diagram. -/
theorem PairSide.wiredTests (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a) (ad : AD w)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m) :
    ∃ G, RealTests w G ∧ ∀ x D Z, val p x D → Passes w G x → Z ∈ X → RawAfter a D Z k →
      ∃ A D₀, PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Z A D₀ ∧
        FreeWing i j c₃ r f t D D₀ ∧ PostCopy w a L W k i j l p₂ e₂ D₀ := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨_,ga,make⟩ := wing.preparedFree H ad num trees bank chart ki ij jl ia rp tp fi desc
  obtain ⟨_,gb,copy⟩ := wing.postCopyTests H ad trees num bank chart ka ki ij ia
  obtain ⟨_,gc,trial⟩ := wing.common.privateTests H hw ad num bank chart ka ki ia ga
  obtain ⟨_,gt,read⟩ := intersectTests H hw gb gc
  obtain ⟨G,gg,get⟩ := intersectTests H hw ga gt
  refine ⟨G,gg,?_⟩
  intro x D Z xd px zx post
  obtain ⟨pa,pt⟩ := (get x).mp px
  obtain ⟨pb,pc⟩ := (read x).mp pt
  obtain ⟨A,D₀,prep,free⟩ := make x D Z xd pa zx post
  refine ⟨A,D₀,prep,free,copy x D Z A D₀ l xd pb post prep ?_⟩
  intro priv
  exact prep.privateTrials H hw trees.height ia ki ij
    ((trial x D xd pc priv).after H hw trees.height ka ki ia post)

#print axioms PairSide.wiredTests
end IU4102.Native
