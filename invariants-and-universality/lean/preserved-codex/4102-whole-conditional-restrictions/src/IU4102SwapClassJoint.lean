import IU4102SwapClass
import IU4102PatchRows
import IU4102IncidentBits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

/-- The two slot permutations required in the middle row. -/
structure MemberRows (w a L W i p₀ p₁ q₀ q₁ σ τ : V) : Prop where
  left : SameFibreRow w a L W i σ
  right : SameFibreRow w a L W i τ
  group₀ : RowRespects σ σ (InGroup p₀) (InGroup p₀)
  group₁ : RowRespects τ τ (InGroup p₁) (InGroup p₁)
  members : RowRespects σ τ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀ p₁ q₀ q₁)
  members₀ : RowRespects σ σ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀ p₀ q₀ q₀)
  members₁ : RowRespects τ τ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁ p₁ q₁ q₁)

theorem ClassSwap.row (sw : ClassSwap w a L W i p m n b d σ) :
    SameFibreRow w a L W i σ := ⟨sw.per,sw.sib⟩

omit [Membership V V] in
theorem Exchange.supply (r s x : V) : ∃ y, Exchange r s x y := by
  by_cases xr : x = r
  · exact ⟨s,.inl ⟨xr,rfl⟩⟩
  by_cases xs : x = s
  · exact ⟨r,.inr (.inl ⟨xs,rfl⟩)⟩
  exact ⟨x,.inr (.inr ⟨xr,xs,rfl⟩)⟩

theorem SharedLabels.exchangeImage (labels : SharedLabels w a L W i q local₀)
    (rb : val q r b) (sd : val q s d) (xt : val q x z) (xy : Exchange r s x y) :
    ∃ u, val q y u ∧ Exchange b d z u := by
  rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨nr,ns,rfl⟩
  · exact ⟨_,sd,.inl ⟨unique labels.labels xt rb,rfl⟩⟩
  · exact ⟨_,rb,.inr (.inl ⟨unique labels.labels xt sd,rfl⟩)⟩
  exact ⟨_,xt,.inr (.inr ⟨fun e => nr (labels.single _ _ _ (e ▸ xt) rb),
    fun e => ns (labels.single _ _ _ (e ▸ xt) sd),rfl⟩)⟩

private def CarriesShared (p q σ r s : V) : Prop :=
  ∀ x y u v z, val σ x y → Exchange r s u v → val p x z → val q u z →
    ∃ t, val p y t ∧ val q v t

private theorem CarriesShared.respects
    (one : CarriesShared p₀ q₀ σ r s) (two : CarriesShared p₁ q₁ τ r s)
    (rev : ∀ x y, val σ x y → val σ y x) (rev' : ∀ x y, val τ x y → val τ y x) :
    RowRespects σ τ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀ p₁ q₀ q₁) := by
  have step {x y z t : V} (xy : val σ x y) (zt : val τ z t) : MemberPair p₀ p₁ q₀ q₁ x z →
      MemberPair p₀ p₁ q₀ q₁ y t := by
    rintro ⟨l,h,xl,zh,u,ul,uh⟩
    obtain ⟨v,uv⟩ := Exchange.supply r s u
    obtain ⟨b,yb,vb⟩ := one _ _ _ _ _ xy uv xl ul
    obtain ⟨d,td,vd⟩ := two _ _ _ _ _ zt uv zh uh
    exact ⟨b,d,yb,td,v,vb,vd⟩
  exact fun _ _ _ _ xy zt => ⟨step xy zt,step (rev _ _ xy) (rev' _ _ zt)⟩

private theorem ClassSwap.carries (labels : SharedLabels w a L W i q local₀)
    (sw : ClassSwap w a L W i p m n b d σ) (rb : val q r b) (sd : val q s d) :
    CarriesShared p q σ r s := by
  intro x y u v z xy uv xz uz
  obtain ⟨t,vt,zt⟩ := labels.exchangeImage rb sd uz uv
  exact ⟨t,(sw.codes xy zt).mp xz,vt⟩

/-- Shared classes are transposed at both ends of the same pair of indices. -/
theorem ClassSwap.shared (left : SharedLabels w a L W i q₀ local₀)
    (right : SharedLabels w a L W i q₁ local₁)
    (first : SharedIndex q₀ q₁ b b') (second : SharedIndex q₀ q₁ d d')
    (sw : ClassSwap w a L W i p₀ m n b d σ) (sw' : ClassSwap w a L W i p₁ m' n' b' d' τ) :
    MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ := by
  obtain ⟨r,rb,rb'⟩ := first
  obtain ⟨s,sd,sd'⟩ := second
  have one := sw.carries left rb sd
  have two := sw'.carries right rb' sd'
  exact ⟨sw.row,sw'.row,sw.group,sw'.group,one.respects two sw.rev sw'.rev,
    one.respects one sw.rev sw.rev,two.respects two sw'.rev sw'.rev⟩

private theorem ClassSwap.alone (H : ZF V) (sw : ClassSwap w a L W i p₀ m n b d σ)
    (kept : CarriesShared p₀ q₀ σ b b) :
    ∃ τ, MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ ∧ ∀ x y, val τ x y → x = y := by
  obtain ⟨τ,per,id'⟩ := identityRow H w
  have rev (x y : V) (xy : val τ x y) : val τ y x := by
    cases id' _ _ xy
    exact xy
  have stable : CarriesShared p₁ q₁ τ b b := by
    intro x y u v z xy uv xz uz
    exact ⟨z,id' _ _ xy ▸ xz,uv.diagonal ▸ uz⟩
  refine ⟨τ,⟨sw.row,⟨per,fun _ _ xy => id' _ _ xy ▸ Siblings.refl⟩,sw.group,?_,
    kept.respects stable sw.rev rev,kept.respects kept sw.rev sw.rev,
    stable.respects stable rev rev⟩,id'⟩
  intro x y z t xy zt
  rw [id' _ _ xy,id' _ _ zt]

/-- A permutation inside one class fixes the common labels. -/
theorem ClassSwap.within (H : ZF V) (sw : ClassSwap w a L W i p₀ m n b d σ)
    (eq : b = d) :
    ∃ τ, MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ ∧ ∀ x y, val τ x y → x = y := by
  subst d
  apply sw.alone H
  intro x y u v z xy uv xz uz
  exact ⟨z,(sw.codes xy (Exchange.equalLabel b z)).mp xz,uv.diagonal ▸ uz⟩

/-- Two unshared classes can move without affecting the other side. -/
theorem ClassSwap.unshared (H : ZF V) (sw : ClassSwap w a L W i p₀ m n b d σ)
    (nb : ¬ Incident q₀ b) (nd : ¬ Incident q₀ d) :
    ∃ τ, MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ ∧ ∀ x y, val τ x y → x = y := by
  apply sw.alone H
  intro x y u v z xy uv xz uz
  have zz : Exchange b d z z := .inr (.inr ⟨fun e => nb ⟨u,e ▸ uz⟩,fun e => nd ⟨u,e ▸ uz⟩,rfl⟩)
  exact ⟨z,(sw.codes xy zz).mp xz,uv.diagonal ▸ uz⟩

#print axioms ClassSwap.shared
#print axioms ClassSwap.within
#print axioms ClassSwap.unshared

end IU4102.Native
