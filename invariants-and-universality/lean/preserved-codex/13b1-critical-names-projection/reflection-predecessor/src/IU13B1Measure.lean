import IU13B2InternalTransfinite

/-! Two formulations of a nonprincipal κ-complete ultrafilter in an
arbitrary membership model, with its own sets and ordinals. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

def Small (M : ZFCModel.{u}) (k I : M.obj) : Prop :=
  ∃ d, M.mem d k ∧ M.AtMost I d

structure Base (M : ZFCModel.{u}) (k U : M.obj) : Prop where
  nonempty : ∃ X, M.mem X U
  sets : ∀ X, M.mem X U → M.sub X k
  free : ∀ X, M.mem X U → ∀ x, ∃ y, M.mem y X ∧ y ≠ x
  inter : ∀ X Y, M.mem X U → M.mem Y U → ∃ Z, M.mem Z U ∧ M.sub Z X ∧ M.sub Z Y

structure Ultra (M : ZFCModel.{u}) (k U : M.obj) : Prop extends Base M k U where
  up : ∀ X Y, M.mem X U → M.sub X Y → M.sub Y k → M.mem Y U
  decide : ∀ X, M.sub X k → M.mem X U ∨ ∃ Y, M.mem Y U ∧ ∀ x, M.mem x Y → ¬M.mem x X
  complete : ∀ d f, M.mem d k → M.Map f d U →
    ∃ Y, M.mem Y U ∧ ∀ i, M.mem i d → M.sub Y (M.app f i)

def Measurable (M : ZFCModel.{u}) (k : M.obj) :=
  M.Card k ∧ M.mem M.omega k ∧ ∃ U, Ultra M k U

def ConstantRows (M : ZFCModel.{u}) (I R X : M.obj) : Prop :=
  ∀ i, M.mem i I → ∀ x y, M.mem x X → M.mem y X → (M.atPair R i x ↔ M.atPair R i y)

def Homogeneous (M : ZFCModel.{u}) (k U : M.obj) : Prop :=
  ∀ d, M.mem d k → ∀ R, ∃ X, M.mem X U ∧ ConstantRows M d R X

theorem Ultra.homogeneous (h : Ultra M k U) : Homogeneous M k U := by
  intro j hj r
  obtain ⟨S,t⟩ := M.relate j U (M.env r)
    (fun s => ∀ x y, M.mem x (s 1) → M.mem y (s 1) →
      (M.atPair (s 2) (s 0) x ↔ M.atPair (s 2) (s 0) y)) (by int16410)
  change M.Rel j U S (fun i X => ∀ x y, M.mem x X → M.mem y X →
    (M.atPair r i x ↔ M.atPair r i y)) at t
  obtain ⟨f,hf,ok⟩ := select t (fun i _ => by
    obtain ⟨A,a⟩ := M.cut k (push r (M.env i))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by int16410)
    change ∀ x, M.mem x A ↔ M.mem x k ∧ M.atPair r i x at a
    rcases h.decide A (fun _ z => ((a _).mp z).1) with v|⟨Y,v,e⟩
    · exact ⟨A,v,fun _ _ p q => ⟨fun _ => ((a _).mp q).2, fun _ => ((a _).mp p).2⟩⟩
    · have b (x) (p : M.mem x Y) (u : M.atPair r i x) : False :=
        e _ p ((a _).mpr ⟨h.sets _ v _ p,u⟩)
      exact ⟨Y,v,fun _ _ p q => ⟨fun z => (b _ p z).elim,fun z => (b _ q z).elim⟩⟩)
  obtain ⟨X,hX,u⟩ := h.complete _ _ hj hf
  exact ⟨_,hX,fun i hi x y hx hy => ok i hi x y (u i hi x hx) (u i hi y hy)⟩

end IU13B1.Large
