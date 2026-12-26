import Degree224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

def Maps (M : Model.{u}) (I X f : M.obj) :=
  (∀ i, M.mem i I → M.mem (read M f i) X) ∧
  ∀ t, M.mem t f ↔ ∃ i, M.mem i I ∧ t = M.ordered i (read M f i)

def space (M : Model.{u}) (I X : M.obj) :=
  onSet M (M.power (M.power (M.power (M.sUnion (M.pair I X))))) (Maps M I X)

def leD (M : Model.{u}) (x y : M.obj) := M.mem x (read M (order M) y)

def merge (M : Model.{u}) (x y : M.obj) := pick M.empty fun z =>
  M.mem z (degrees M) ∧ leD M x z ∧ leD M y z ∧
    ∀ w, M.mem w (degrees M) → leD M x w → leD M y w → leD M z w

def row (M : Model.{u}) (a r i : M.obj) :=
  merge M (read M (projection M) (read M a i)) (read M (projection M) (read M r i))

def draw (M : Model.{u}) (I a r : M.obj) := graph M I (row M a r)

variable [Logic M] {Γ : Type u} {A : Ctx M Γ}
theorem maps_iff (I X f : M.obj) : M.mem f (space M I X) ↔ Maps M I X f := by
  rw [space, on_iff _ (p:=Maps M I X) (by unfold Maps; code224)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  let U := M.sUnion (M.pair I X)
  have sub {x y : M.obj} (hx : M.mem x U) (hy : M.mem y U) :
      M.mem (M.pair x y) (M.power U) := by
    apply (M.power_spec _ _).mpr
    intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> assumption
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (h.2 t).mp ht
  have a : M.mem i U := (M.union_spec _ _).mpr ⟨I,(M.pair_spec _ _ _).mpr (.inl rfl),hi⟩
  have b : M.mem (read M f i) U :=
    (M.union_spec _ _).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inr rfl),h.1 i hi⟩
  apply (M.power_spec _ _).mpr
  intro p hp
  rcases (M.pair_spec _ _ _).mp hp with rfl|rfl
  · exact sub a a
  · exact sub a b

theorem graphV (I : M.obj) {f : Γ → M.obj → M.obj}
    (h : V A.up.up.up (fun a => f a.1.1.1 a.2)) :
    V A (fun a => graph M I (f a)) := by
  unfold graph
  apply Logic.sel
  · exact Logic.fixed _
  apply Logic.all; apply Logic.iff
  · code224
  apply Logic.ex; apply Logic.both
  · code224
  apply Logic.eq
  · code224
  exact Logic.pair (Logic.last _) h

theorem mergeV {f g : Γ → M.obj} (h : V A f) (k : V A g) :
    V A (fun a => merge M (f a) (g a)) := by
  unfold merge leD
  apply Logic.sel
  · exact Logic.fixed _
  code224

theorem drawV (I a : M.obj) {r : Γ → M.obj} (hr : V A r) :
    V A (fun t => draw M I a (r t)) := by
  unfold draw
  apply graphV
  unfold row
  apply mergeV <;> code224

variable [Computation M]
theorem merge_join (r s : Real M) : merge M (degree r) (degree s) = degree (join r s) := by
  let P := fun z => M.mem z (degrees M) ∧ leD M (degree r) z ∧ leD M (degree s) z ∧
    ∀ w, M.mem w (degrees M) → leD M (degree r) w → leD M (degree s) w → leD M z w
  have test (t : Real M) : P (degree t) ↔ TLe t (join r s) ∧ TLe (join r s) t := by
    constructor
    · rintro ⟨_,a,b,k⟩
      exact ⟨(order_read _ _).mp (k _ ((deg_mem _).mpr ⟨_,rfl⟩)
        ((order_read _ _).mpr (Computation.lower r s)) ((order_read _ _).mpr (Computation.upper r s))),
        Computation.sup ((order_read _ _).mp a) ((order_read _ _).mp b)⟩
    · rintro ⟨a,b⟩
      refine ⟨(deg_mem _).mpr ⟨_,rfl⟩,(order_read _ _).mpr (Computation.trans (Computation.lower r s) b),
        (order_read _ _).mpr (Computation.trans (Computation.upper r s) b),?_⟩
      intro w hw u v
      obtain ⟨p,rfl⟩ := (deg_mem _).mp hw
      exact (order_read _ _).mpr (Computation.trans a
        (Computation.sup ((order_read _ _).mp u) ((order_read _ _).mp v)))
  have eq (z) (h : P z) : z = degree (join r s) := by
    obtain ⟨t,rfl⟩ := (deg_mem _).mp h.1
    exact (Computation.eq _ _).mpr ((test t).mp h)
  exact eq _ (unique (P:=P) ⟨_,(test _).mpr ((Computation.eq _ _).mp rfl)⟩
    (fun x y hx hy => (eq x hx).trans (eq y hy).symm))

theorem sample_row {I i : M.obj} (a r : M.obj) (hi : M.mem i I)
    (ha : Maps M I (M.power M.omega) a) (hr : Maps M I (M.power M.omega) r) :
    read M (draw M I a r) i = degree (join (tape M (read M a i)) (tape M (read M r i))) := by
  have v : V (base M) (row M a r) := by unfold row; apply mergeV <;> code224
  have l (z) (h : M.mem z (M.power M.omega)) :
      read M (projection M) z = degree (tape M z) :=
    lookup (Computation.deg (f:=fun x => tape M x) (tapeV Logic.root)) h
  rw [draw, lookup v hi, row, l _ (ha.1 i hi), l _ (hr.1 i hi),merge_join]

end IU224
