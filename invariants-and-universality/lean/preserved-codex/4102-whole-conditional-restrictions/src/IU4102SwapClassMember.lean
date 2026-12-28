import IU4102SwapClassJoint
import IU4102PairPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

theorem ClassSwap.fixedMember (sw : ClassSwap w a L W i p m n b d σ)
    (mb : val p m b) (nd : val p n d) (xy : val σ x y)
    (mx : ¬ InGroup p m x) (nx : ¬ InGroup p n x) : x = y :=
  sw.fixed x y xy (fun xb => mx ⟨b,mb,xb⟩) (fun xd => nx ⟨d,nd,xd⟩)

theorem ClassSwap.fixedSingle (sw : ClassSwap w a L W i p m n b b σ)
    (xy : val σ x y) (xm : x ≠ m) (xn : x ≠ n) : x = y :=
  ((((sw.single rfl x y xy).resolve_left fun h => xm h.1).resolve_left
    fun h => xn h.1).2.2).symm

theorem ClassLabels.swapAt (H : ZF V) (hw : omega w)
    (labels : ClassLabels w a L W i p mult) (mb : val p m b) (nd : val p n d)
    (sib : Siblings w a L W i m n) : ∃ σ, ClassSwap w a L W i p m n b d σ :=
  labels.swapClass H hw mb nd ((labels.parent _ _ mb).symm.trans
    (sib.trans (labels.parent _ _ nd)))

/-- Realize the corresponding swap on the other side, with the same
two labels of the shared numbering. -/
theorem ClassSwap.partner (H : ZF V) (hw : omega w)
    (labels : ClassLabels w a L W i p₁ mult₁)
    (left : SharedLabels w a L W i q₀ local₀) (right : SharedLabels w a L W i q₁ local₁)
    (sw : ClassSwap w a L W i p₀ m n b d σ)
    (sib : Siblings w a L W i b d) (common : Incident q₀ b) (common' : Incident q₀ d) :
    ∃ τ m' n' b' d', val p₁ m' b' ∧ val p₁ n' d' ∧ SharedIndex q₀ q₁ b b' ∧
      SharedIndex q₀ q₁ d d' ∧ ClassSwap w a L W i p₁ m' n' b' d' τ ∧
      MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ := by
  obtain ⟨u,ub⟩ := common
  obtain ⟨v,vd⟩ := common'
  obtain ⟨b',ub'⟩ := total right.labels (typed left.labels ub).1
  obtain ⟨d',vd'⟩ := total right.labels (typed left.labels vd).1
  obtain ⟨m',mb⟩ := labels.covers b' (typed right.labels ub').2
  obtain ⟨n',nd⟩ := labels.covers d' (typed right.labels vd').2
  have bb : SharedIndex q₀ q₁ b b' := ⟨u,ub,ub'⟩
  have dd : SharedIndex q₀ q₁ d d' := ⟨v,vd,vd'⟩
  obtain ⟨τ,sw'⟩ := labels.swapClass H hw mb nd
    ((bb.sameParent left right).symm.trans (sib.trans (dd.sameParent left right)))
  exact ⟨τ,m',n',b',d',mb,nd,bb,dd,sw',sw.shared left right bb dd sw'⟩

/-- Choose a joint pair exchanging two specified members. The other side
can move only at partners of their classes. It stays fixed if the two
classes coincide or if they are unshared. -/
theorem ClassLabels.swapMember (H : ZF V) (hw : omega w)
    (labels : ClassLabels w a L W i p₀ mult₀) (other : ClassLabels w a L W i p₁ mult₁)
    (left : SharedLabels w a L W i q₀ local₀) (right : SharedLabels w a L W i q₁ local₁)
    (mb : val p₀ m b) (nd : val p₀ n d) (sib : Siblings w a L W i m n)
    (kind : Incident q₀ b ↔ Incident q₀ d) :
    ∃ σ τ, MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ ∧ ClassSwap w a L W i p₀ m n b d σ ∧
      (∀ x y, val τ x y → ¬ MemberPair p₀ p₁ q₀ q₁ m x → ¬ MemberPair p₀ p₁ q₀ q₁ n x → x = y) ∧
      (b = d ∨ ¬ Incident q₀ b → ∀ x y, val τ x y → x = y) := by
  have bd := (labels.parent _ _ mb).symm.trans (sib.trans (labels.parent _ _ nd))
  obtain ⟨σ,sw⟩ := labels.swapClass H hw mb nd bd
  by_cases eq : b = d
  · obtain ⟨τ,rows,stationary⟩ := sw.within H (p₁:=p₁) (q₀:=q₀) (q₁:=q₁) eq
    exact ⟨σ,τ,rows,sw,fun _ _ xy _ _ => stationary _ _ xy,fun _ => stationary⟩
  by_cases ib : Incident q₀ b
  · obtain ⟨τ,m',n',b',d',_,_,bb,dd,sw',rows⟩ := sw.partner H hw other left right bd ib (kind.mp ib)
    refine ⟨σ,τ,rows,sw,?_,fun bad => ((bad.resolve_left eq) ib).elim⟩
    intro x y xy mx nx
    exact sw'.fixed _ _ xy (fun xb => mx ⟨_,_,mb,xb,bb⟩) (fun xd => nx ⟨_,_,nd,xd,dd⟩)
  obtain ⟨τ,rows,stationary⟩ := sw.unshared H (p₁:=p₁) (q₁:=q₁) ib (fun id' => ib (kind.mpr id'))
  exact ⟨σ,τ,rows,sw,fun _ _ xy _ _ => stationary _ _ xy,fun _ => stationary⟩

#print axioms ClassSwap.fixedMember
#print axioms ClassSwap.fixedSingle
#print axioms ClassLabels.swapAt
#print axioms ClassSwap.partner
#print axioms ClassLabels.swapMember

end IU4102.Native
