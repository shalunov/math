import IU4102PatchRows
import IU4102PairPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W z₀ k i j U T U₀ U₁ r m n b c d x y f g h σ τ ρ α β : V}
variable {c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁ : V}
variable {priv₀ priv₁ local₀ local₁ mult : Prop}
variable {part : V → V → Prop}

/-- A fibre is stationary when its image under the prefix action is
itself. Reset its internal permutation to the identity. -/
structure ResetRow (w a L W r f σ : V) : Prop where
  per : SlotPermutation w σ
  read : ∀ x z, val σ x z → ∃ y, val f x y ∧
    ((Siblings w a L W r x y ∧ z = x) ∨ (¬ Siblings w a L W r x y ∧ z = y))

structure InertRow (w a L W T r σ : V) : Prop where
  fit : FitsBank w a L W r T σ
  fixed : ∀ x y, val σ x y → Siblings w a L W r x y → x = y

theorem CrossRow.siblings (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W T) (ra : r ∈ a)
    (one : CrossRow w a L W T r b f) (two : CrossRow w a L W T r b g)
    (xy : val f x y) (mn : val g m n) :
    Siblings w a L W r x m ↔ Siblings w a L W r y n := by
  obtain ⟨u,xu⟩ := per.defined ra (typed one.per.1 xy).1
  obtain ⟨v,mv⟩ := per.defined ra (typed two.per.1 mn).1
  have sy := one.sib _ _ _ xy xu
  have sn := two.sib _ _ _ mn mv
  exact (per.siblingsIff H trees xu mv).trans
    ⟨fun s => sy.symm.trans (s.trans sn),fun s => sy.trans (s.trans sn.symm)⟩

theorem CrossRow.reset (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W T) (ra : r ∈ a)
    (one : CrossRow w a L W T r b f) : ∃ σ, ResetRow w a L W r f σ := by
  obtain ⟨σ,gs,read⟩ := codedGraph (A:=el w) (T:=el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun x z => ∃ y, val f x y ∧
      ((Siblings w a L W r x y ∧ z = x) ∨ (¬ Siblings w a L W r x y ∧ z = y)))
    (ex (both (valF 3 2 0) (alt (both (siblingsF 4 5 6 7 8 2 0) (.eq 1 2))
      (both (.imp (siblingsF 4 5 6 7 8 2 0) .bot) (.eq 1 0)))))
    (push f (push w (push a (push L (push W fun _ => r)))))
    (by intros; simp only [exS,andS,orS,valS,siblingsS,sat,Not,push]) (by
      intro x xw
      obtain ⟨y,xy⟩ := total one.per.1 xw
      by_cases sib : Siblings w a L W r x y
      · refine ⟨x,xw,fun z => ⟨?_,fun eq => ⟨y,xy,.inl ⟨sib,eq⟩⟩⟩⟩
        rintro ⟨t,xt,ht⟩
        cases unique one.per.1 xy xt
        exact (ht.resolve_right fun h => h.1 sib).2
      refine ⟨y,(typed one.per.1 xy).2,fun z => ⟨?_,fun eq => ⟨y,xy,.inr ⟨sib,eq⟩⟩⟩⟩
      rintro ⟨t,xt,ht⟩
      cases unique one.per.1 xy xt
      exact (ht.resolve_left fun h => sib h.1).2)
  refine ⟨σ,⟨gs,?_,?_⟩,fun x z xz => ((read x z).mp xz).2⟩
  · intro x m z xz mz
    obtain ⟨y,xy,hx⟩ := ((read x z).mp xz).2
    obtain ⟨n,mn,hm⟩ := ((read m z).mp mz).2
    have step := one.siblings H trees per ra one xy mn
    rcases hx with ⟨sx,zx⟩|⟨nx,zy⟩ <;> rcases hm with ⟨sm,zm⟩|⟨nm,zn⟩
    · exact zx.symm.trans zm
    · have xn := zx.symm.trans zn
      exact (nm ((step.mpr (sx.symm.trans (xn ▸ Siblings.refl))).symm.trans
        (xn ▸ Siblings.refl))).elim
    · have ym := zy.symm.trans zm
      exact (nx ((step.mpr ((show Siblings w a L W r y m by rw [ym]; exact Siblings.refl).trans sm)).trans
        (by rw [ym]; exact Siblings.refl))).elim
    exact one.per.2.1 x m n ((zy.symm.trans zn) ▸ xy) mn
  intro y yw
  obtain ⟨x,xy⟩ := one.per.2.2 y yw
  by_cases sib : Siblings w a L W r x y
  · obtain ⟨n,yn⟩ := total one.per.1 yw
    exact ⟨y,(read y y).mpr ⟨yw,n,yn,.inl ⟨(one.siblings H trees per ra one xy yn).mp sib,rfl⟩⟩⟩
  exact ⟨x,(read x y).mpr ⟨(typed one.per.1 xy).1,y,xy,.inr ⟨sib,rfl⟩⟩⟩

theorem ResetRow.inert (one : CrossRow w a L W T r b f) (row' : ResetRow w a L W r f σ) :
    InertRow w a L W T r σ := by
  refine ⟨fun _ => ⟨row'.per,?_⟩,?_⟩
  · intro x z h xz xh
    obtain ⟨y,xy,hz⟩ := row'.read x z xz
    rcases hz with ⟨sib,rfl⟩|⟨_,rfl⟩
    · exact (one.sib _ _ _ xy xh).trans sib.symm
    exact one.sib _ _ _ xy xh
  intro x z xz same
  obtain ⟨y,_,hz⟩ := row'.read x z xz
  rcases hz with ⟨_,rfl⟩|⟨no,rfl⟩
  · rfl
  exact (no same).elim

theorem RowRespects.reset (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W T) (ra : r ∈ a)
    (one : CrossRow w a L W T r b f) (two : CrossRow w a L W T r b g)
    (left : ResetRow w a L W r f σ) (right : ResetRow w a L W r g τ)
    (sib : ∀ m n, part m n → Siblings w a L W r m n)
    (ok : RowRespects f g part part) : RowRespects σ τ part part := by
  intro x z m t xz mt
  obtain ⟨y,xy,hx⟩ := left.read x z xz
  obtain ⟨n,mn,hm⟩ := right.read m t mt
  have step := one.siblings H trees per ra two xy mn
  rcases hx with ⟨sx,hx⟩|⟨nx,hx⟩ <;> rcases hm with ⟨sm,hm⟩|⟨nm,hm⟩ <;> subst z t
  · exact Iff.rfl
  · have no (xm : Siblings w a L W r x m) : False :=
      nm (xm.symm.trans (sx.trans (step.mp xm)))
    exact iff_of_false (fun p => no (sib _ _ p)) (fun p =>
      no (step.mpr (sx.symm.trans (sib _ _ p))))
  · have no (xm : Siblings w a L W r x m) : False :=
      nx (xm.trans (sm.trans (step.mp xm).symm))
    exact iff_of_false (fun p => no (sib _ _ p)) (fun p =>
      no (step.mpr ((sib _ _ p).trans sm)))
  exact ok x y m n xy mn

theorem InGroup.sameParent (lab : ClassLabels w a L W r f mult)
    (mem : InGroup f m n) : Siblings w a L W r m n := by
  obtain ⟨x,mx,nx⟩ := mem
  exact (lab.parent m x mx).trans (lab.parent n x nx).symm

theorem fixedRowRespects (fixed : ∀ m n, val f m n → m = n)
    (part : V → V → Prop) : RowRespects f f part part := by
  intro m n x y mn xy
  rw [fixed _ _ mn,fixed _ _ xy]

theorem fixedRowInert (off : r ∉ a) (fixed : ∀ m n, val f m n → m = n) :
    InertRow w a L W T r f :=
  ⟨fun ra => (off ra).elim,fun m n mn _ => fixed m n mn⟩

#print axioms CrossRow.reset
#print axioms RowRespects.reset
#print axioms ResetRow.inert
end IU4102.Native
