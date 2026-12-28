import IU4102SwapClassMember
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

variable {c₀ c₁ e₀ e₁ z₀ : V}

theorem MemberRows.reverse (rows : MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ) :
    MemberRows w a L W i p₁ p₀ q₁ q₀ τ σ := by
  have flip (x y : V) : MemberPair p₁ p₀ q₁ q₀ x y ↔ MemberPair p₀ p₁ q₀ q₁ y x :=
    ⟨fun ⟨b,d,xb,yd,l,lb,ld⟩ => ⟨d,b,yd,xb,l,ld,lb⟩,
      fun ⟨d,b,yd,xb,l,ld,lb⟩ => ⟨b,d,xb,yd,l,lb,ld⟩⟩
  exact ⟨rows.right,rows.left,rows.group₁,rows.group₀,fun _ _ _ _ xy rs =>
    (flip _ _).trans ((rows.members _ _ _ _ rs xy).trans (flip _ _).symm),
    rows.members₁,rows.members₀⟩

theorem RowRespects.stationary {part : V → V → Prop}
    (fixed : ∀ x y, val f x y → x = y) : RowRespects f f part part := by
  intro x y r s xy rs
  rw [fixed _ _ xy,fixed _ _ rs]

theorem SameFibreRow.stationary (perm : SlotPermutation w f) (fixed : ∀ x y, val f x y → x = y) :
    SameFibreRow w a L W i f :=
  ⟨perm,fun _ _ xy => fixed _ _ xy ▸ Siblings.refl⟩

theorem MemberRows.patch (rows : MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ)
    (fixed : ∀ x y, val f x y → x = y) :
    PatchRespects c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f f σ τ f f :=
  ⟨RowRespects.stationary fixed,RowRespects.stationary fixed,RowRespects.stationary fixed,
    rows.group₀,rows.group₁,rows.members,rows.members₀,rows.members₁,
    RowRespects.stationary fixed,RowRespects.stationary fixed⟩

theorem ClassSwap.extraPatch (sw : ClassSwap w a L W j e₀ m n b d σ)
    (fixed : ∀ x y, val f x y → x = y) :
    PatchRespects c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f f f f σ f :=
  ⟨RowRespects.stationary fixed,RowRespects.stationary fixed,RowRespects.stationary fixed,
    RowRespects.stationary fixed,RowRespects.stationary fixed,RowRespects.stationary fixed,
    RowRespects.stationary fixed,RowRespects.stationary fixed,sw.group,RowRespects.stationary fixed⟩

theorem MemberRows.joint (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (rows : MemberRows w a L W i p₀ p₁ q₀ q₁ σ τ) :
    ∃ U T f, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U T ∧
      FixedBelow k U ∧ FixedBelow k T ∧
      ActiveRows a L W k i j U f σ f ∧ ActiveRows a L W k i j T f τ f ∧
      ∀ x y, val f x y → x = y := by
  obtain ⟨f,perm,id'⟩ := identityRow H w
  have krow : SameFibreRow w a L W k f := SameFibreRow.stationary perm id'
  have jrow : SameFibreRow w a L W j f := SameFibreRow.stationary perm id'
  obtain ⟨U,T,joint,below,below',one,two⟩ := jointRows H trees zz tr ki ij ka
    krow krow rows.left rows.right jrow jrow
    (rows.patch (c₀:=c₀) (c₁:=c₁) (e₀:=e₀) (e₁:=e₁) id')
  exact ⟨U,T,f,joint,below,below',one,two,id'⟩

theorem ClassSwap.extraJoint (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (sw : ClassSwap w a L W j e₀ m n b d σ) :
    ∃ U T f, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U T ∧
      FixedBelow k U ∧ FixedBelow k T ∧
      ActiveRows a L W k i j U f f σ ∧ ActiveRows a L W k i j T f f f ∧
      ∀ x y, val f x y → x = y := by
  obtain ⟨f,perm,id'⟩ := identityRow H w
  have krow : SameFibreRow w a L W k f := SameFibreRow.stationary perm id'
  have irow : SameFibreRow w a L W i f := SameFibreRow.stationary perm id'
  have jrow : SameFibreRow w a L W j f := SameFibreRow.stationary perm id'
  obtain ⟨U,T,joint,below,below',one,two⟩ := jointRows H trees zz tr ki ij ka
    krow krow irow irow sw.row jrow
    (sw.extraPatch (c₀:=c₀) (c₁:=c₁) (p₀:=p₀) (p₁:=p₁) (q₀:=q₀) (q₁:=q₁) (e₁:=e₁) id')
  exact ⟨U,T,f,joint,below,below',one,two,id'⟩

#print axioms MemberRows.reverse
#print axioms MemberRows.patch
#print axioms ClassSwap.extraPatch
#print axioms MemberRows.joint
#print axioms ClassSwap.extraJoint

end IU4102.Native
