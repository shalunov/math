import IU4102CrossMatching
import IU4102NativePullLabels
import IU4102PrefixPullback
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k U U' σ τ b d : V}

structure CrossRow (w a L W U k b σ : V) : Prop where
  per : SlotPermutation w σ
  sib : ∀ m n h, val σ m n → rel U k m h → Siblings w a L W k h n
  far : ∀ m n, val σ m n → m ∈ b → n ∉ b

def RowRespects (σ τ : V) (part part' : V → V → Prop) : Prop :=
  ∀ m n r s, val σ m n → val τ r s → (part m r ↔ part' n s)

def CrossSharedCodes (c c' σ ρ : V) : Prop :=
  ∀ x y m n, val σ x y → val ρ m n → (val c m x ↔ val c' n y)

def CrossClassCodes (p p' σ ρ : V) : Prop :=
  ∀ x y m n, val σ x y → val ρ m n → (val p x m ↔ val p' y n)

theorem CrossRow.shorten (row' : CrossRow w a L W U k d σ) (bd : sub b d) :
    CrossRow w a L W U k b σ :=
  ⟨row'.per,row'.sib,fun m n mn mb nb => row'.far m n mn (bd m mb) (bd n nb)⟩

theorem CrossRow.inverse (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (inv : ∀ r y x, rel U' r y x ↔ rel U r x y) (move : CrossRow w a L W U k b σ) :
    ∃ τ, CrossRow w a L W U' k b τ ∧ ∀ n m, val τ n m ↔ val σ m n := by
  obtain ⟨τ,per,read⟩ := invertModelBijection (A := el w) (B := el w) (b := σ) H
    ⟨w,fun _ => Iff.rfl⟩ ⟨move.per.1,move.per.2.1,move.per.2.2⟩
  refine ⟨τ,⟨⟨per.graph,per.inj,per.onto⟩,?_,fun n m nm nb mb =>
    move.far _ _ ((read _ _).mp nm) mb nb⟩,read⟩
  intro n m h nm nh
  obtain ⟨s,ms⟩ := act.defined ka (typed per.graph nm).2
  exact (act.siblingsIff H trees ((inv _ _ _).mp nh) ms).mpr
    (move.sib _ _ _ ((read _ _).mp nm) ms).symm

/-- Move all small labels out of the given square while retaining
the fibres prescribed by the existing tree action. -/
theorem TreeAction.crossBase (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (act : TreeAction w a L W U) (ka : k ∈ a) (bw : b ∈ w) :
    ∃ σ, CrossRow w a L W U k b σ := by
  have hw := trees.nats
  obtain ⟨_,_,rich⟩ := trees.richRosters H ad k
  let edge := fun x y => (∀ h, rel U k x h → Siblings w a L W k h y) ∧ ¬ (x ∈ b ∧ y ∈ b)
  have large (x d : V) (xw : x ∈ w) (dw : d ∈ w) :
      ∃ y, y ∈ w ∧ y ∉ d ∧ y ∉ b ∧ Siblings w a L W k x y := by
    obtain ⟨l,lw,dl,bl⟩ := jointLength H hw dw bw
    obtain ⟨y,yw,yl,_,sib⟩ := aboveFinite H hw (fun _ h => h.1) (rich.all x xw) lw
    exact ⟨y,yw,fun yd => yl (dl _ yd),fun yb => yl (bl _ yb),sib⟩
  have forth : RoomForRows w edge := by
    intro x xw
    right
    intro d dw
    obtain ⟨h,xh⟩ := act.defined ka xw
    obtain ⟨y,yw,yd,yb,sib⟩ := large h d (act.types xh).2.2 dw
    exact ⟨y,yw,yd,fun _ xr => act.single xh xr ▸ sib,fun bad => yb bad.2⟩
  have back : RoomForRows w (fun y x => edge x y) := by
    intro y yw
    right
    intro d dw
    obtain ⟨r,ry⟩ := act.ontoAt ka yw
    obtain ⟨x,xw,xd,xb,sib⟩ := large r d (act.types ry).2.1 dw
    exact ⟨x,xw,xd,fun _ xh => (act.siblingsIff H trees xh ry).mp sib.symm,
      fun bad => xb bad.1⟩
  obtain ⟨σ,per,step⟩ := matchRows H hw edge
    (both (.all (.imp (relF 5 6 3 0) (siblingsF 4 7 8 9 6 0 1)))
      (.imp (both (.mem 2 9) (.mem 0 9)) .bot))
    (push U (push k (push a (push L (push W fun _ => b)))))
    (by intros; simp only [edge,andS,sat,relS,siblingsS,Not,push]) forth back
  exact ⟨σ,per,fun _ _ h mn => (step _ _ mn).1 h,fun _ _ mn mb nb => (step _ _ mn).2 ⟨mb,nb⟩⟩

#print axioms CrossRow.shorten
#print axioms CrossRow.inverse
#print axioms TreeAction.crossBase
end IU4102.Native
