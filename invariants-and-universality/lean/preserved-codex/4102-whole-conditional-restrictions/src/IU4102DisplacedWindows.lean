import IU4102DisplacedCylinders
import IU4102WindowBank
import IU4102TreeObservers
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N L W e X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ d S b B
  S₀ S₁ D E Y A T Z U U₀ U₁ D₀ D₁ E₀ E₁ Y₀ Y₁ r m n x : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

variable {u v : V}

theorem OpenTypedChart.indexWindowsOfDisplacement (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₁ local₁)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (move : ∀ d B, d ∈ w → B ∈ w → ∃ U₀ U₁,
      CrossBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ ∧
      WindowDisplacement w I z o N d k i j B U₀ ∧ WindowDisplacement w I z o N d k i j B U₁) :
    IndexWindows w a L W V₀ V₁ := by
  intro s t d gs gt dw
  obtain ⟨B,Bw,compatible⟩ := full.displacedCylinders H trees num bank chart ka ki ij wing mid dw
  obtain ⟨U₀,U₁,cross,left,right⟩ := move d B dw Bw
  obtain ⟨s',t',Y₀,Y₁,Z₀,Z₁,ss',tt',sy₀,sy₁,tz₀,tz₁,m₀,m₁⟩ :=
    compatible U₀ U₁ cross.asJoint left right s t gs gt
  have mv : CrossMoves w a L W V₀ V₁ V₀ V₁ U₀ U₁ s' t' :=
    ⟨fun _ _ y z => unique full.graphs.1 sy₀ y ▸ unique full.graphs.1 tz₀ z ▸ m₀,
      fun _ _ y z => unique full.graphs.2 sy₁ y ▸ unique full.graphs.2 tz₁ z ▸ m₁⟩
  obtain ⟨g,h,og,oh,ig,ih,read⟩ :=
    cross.windows H trees num bank chart prod ka ki ij wing mid wing mid full full
      (typed full.graphs.1 sy₀).1 (typed full.graphs.1 tz₀).1 dw mv
  refine ⟨g,h,og,oh,fun r x rx => ss'.trans (ig r x rx),
    fun r y ry => tt'.trans (ih r y ry),?_⟩
  intro r x y rx ry
  obtain ⟨first,second⟩ := read r x y rx ry
  exact ⟨fun _ _ m n => ⟨U₀,first _ _ m n⟩,fun _ _ m n => ⟨U₁,second _ _ m n⟩⟩

#print axioms OpenTypedChart.indexWindowsOfDisplacement
end IU4102.Native
