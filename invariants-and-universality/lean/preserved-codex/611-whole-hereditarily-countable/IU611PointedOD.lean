import IU611PointedMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {Δ : Frame M α}

theorem presentationPure {d r f : α → M.obj} (hd : Var Δ d) (hr : Var Δ r) (hf : Var Δ f) :
    L.Pure Δ (fun x => Presentation M (d x) (r x) (f x)) := by
  let P := fun d f => ∀ x y t, M.mem x d → M.mem y d →
    M.atPair f x t → M.atPair f y t → x = y
  apply L.Pure.congr (P:=fun x => M.sub (d x) M.omega ∧ Square M (r x) (d x) ∧
    Fold M (d x) (r x) (f x) ∧ P (d x) (f x))
  · unfold P Square;repeat' first | apply L.Pure.fold | pureStep
  intro x
  unfold Presentation
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right ?_))
  intro h
  constructor
  · intro k i j hi hj e
    apply k i j _ hi hj (h.1.2 _ hi)
    rw [e]
    exact h.1.2 _ hj
  exact fun k i j _ hi hj l m => k i j hi hj ((val h.1 l).2.symm.trans (val h.1 m).2)

theorem pointedPure {x y : α → M.obj} (hx : Var Δ x) (hy : Var Δ y) :
    L.Pure Δ (fun a => Pointed M (x a) (y a)) := by
  unfold Pointed Marks Mark
  repeat' first | apply presentationPure | apply L.Pure.encode | pureStep

theorem realOntoOD (hc : Cantor M c) (ot : OD M w w t) (tr : M.isTrans t)
    (sm : M.AtMost t M.omega) (ne : t ≠ M.empty) :
    ∃ p, M.Map p c t ∧ M.Onto p c t ∧ OD M w w p ∧
      ∀ x, M.mem x c → Select M t x (M.app p x) := by
  obtain ⟨p,m,o,k⟩ := realOnto hc tr sm ne
  refine ⟨_,m,o,?_,k⟩
  let P := fun t c q => M.Map q c t ∧ ∀ x y, M.atPair q x y → Select M t x y
  apply odFromTwo ot (cantorOD w hc) (P:=P)
  · intro α Δ T C Q ht hc hq
    unfold P Select
    repeat' first | apply pointedPure | pureStep
  intro q
  constructor
  · rintro ⟨n,g⟩
    exact graphExt (graph n) (graph m)
      (fun _ i => selectUnique (g _ _ (n.2 _ i).2) (k _ i))
  rintro rfl
  refine ⟨m,?_⟩
  intro x y e
  obtain ⟨u,rfl⟩ := val (graph m) e
  exact k x u

end IU611.Fusion
