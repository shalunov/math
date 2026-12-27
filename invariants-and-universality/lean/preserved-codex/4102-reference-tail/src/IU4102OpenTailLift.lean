import IU4102LiftGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}


theorem LiftGraph.isOpen (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (lift' : LiftGraph w I z o N L W U g) : OpenParam w g := by
  have hw := trees.nats
  obtain ⟨U',inv,rev⟩ := per.inverse H
  obtain ⟨h,back⟩ := liftGraph H num bank inv trees
  have flip (x y : V) : val g x y ↔ val h y x := by
    rw [lift'.read,back.read]
    exact ⟨fun r => ⟨r.2.1,r.2.reverse H num bank per trees inv rev r.1⟩,
      fun r => ⟨r.2.1,r.2.reverse H num bank inv trees per (fun i l k => (rev i k l).symm) r.1⟩⟩
  refine ⟨lift'.fn,fun _ _ _ xy kw => controlByDigits H hw
    (fun _ jw => lift'.localDigit H num bank per trees xy jw) kw,?_⟩
  intro x y k xy kw
  obtain ⟨l,lw,read⟩ := controlByDigits H hw
    (fun _ jw => back.localDigit H num bank inv trees ((flip x y).mp xy) jw) kw
  refine ⟨l,lw,?_⟩
  intro v gv eq
  obtain ⟨u,vu⟩ := total back.fn gv
  exact ⟨u,(flip u v).mpr vu,read v u vu eq⟩

theorem openTransport (H : ZF V) (hw : omega w) (ad : AD w) (og : OpenParam w g)
    (A' : RealTests w A) (B' : RealTests w B) :
    ∃ x y, val g x y ∧ Passes w A x ∧ Passes w B y := by
  obtain ⟨S,gS,read⟩ := doubleTests H hw B' og og
  obtain ⟨D,gD,combine⟩ := intersectTests H hw A' gS
  obtain ⟨x,gx,pass⟩ := passRealTests H hw ad gD
  obtain ⟨y,xy⟩ := total og.fn gx
  obtain ⟨ax,sx⟩ := (combine x).mp pass
  exact ⟨x,y,xy,ax,(read x y y xy xy sx).1⟩

theorem TrialStream.isZero (stream : TrialStream w I z o x b p) (nw : n ∈ w) :
    ZeroTrial w I z o x b n ↔ ∃ t, val p n t ∧ void t :=
  ⟨fun ⟨t,dt,zt⟩ => ⟨t,(stream.2 n t).mpr ⟨nw,dt⟩,zt⟩,
    fun ⟨t,nt,zt⟩ => ⟨t,((stream.2 n t).mp nt).2,zt⟩⟩

theorem TrialCell.zeroRank (H : ZF V)
    (sp : TrialStream w I z o x b p) (sq : TrialStream w I z o y d p)
    (l : TrialCell w I z o x i b f) (r' : TrialCell w I z o y i d h) (zi : void i) : f = h := by
  have real {x b f : V} (v : TrialCell w I z o x i b f) : TrialReal w I z o x b f := by
    rcases v with ⟨_,u⟩|⟨⟨j,ji⟩,_⟩|⟨li,_⟩
    · exact u
    · exact (zi j (succMem ji)).elim
    exact (li.1 zi).elim
  apply graphValUnique H (real l).1 (real r').1
  intro n t
  rw [(real l).2 n t,(real r').2 n t]
  by_cases nw : n ∈ w
  · unfold TrialBit
    rw [sp.isZero nw,sq.isZero nw]
  exact iff_of_false (fun a' => nw a'.1) (fun a' => nw a'.1)

theorem TrialCell.atLimit (li : lim i) (v : TrialCell w I z o x i b f) :
    TrialStream w I z o x b f :=
  ((v.resolve_left fun a' => li.1 a'.1).resolve_left fun a' => li.2 a'.1).2

theorem TrialCell.atStep (ji : succ j i) (v : TrialCell w I z o x i b f) :
    TrialMask w I z o x b f :=
  ((v.resolve_left fun a' => a'.1 j (succMem ji)).resolve_right fun a' => a'.1.2 ⟨j,ji⟩).2


end IU4102.Native
