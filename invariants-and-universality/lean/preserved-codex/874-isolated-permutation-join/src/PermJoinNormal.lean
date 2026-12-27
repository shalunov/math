import PermJoinMarks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v l m : Γ → B.obj}
variable {q' Z' s T : M.obj}

def Normal (M : Sets.{u}) (I J U δ L x o q : M.obj) :=
  ∃ y r, M.mem y o ∧ M.mem r q ∧ Pattern M I J U δ x y ∧ Copies M L y r

def Chart (M : Sets.{u}) (R I J U δ L x o q : M.obj) :=
  ∃ y r, M.mem y o ∧ M.mem r q ∧
    (∀ i, M.mem i I → ∀ j, M.mem j J → (Seen M R x y i j ↔ M.mem i U ∧ M.atPair δ i j)) ∧
    Copies M L y r

theorem dChart (R I J U δ L : B.obj) (dx : V A u) (do' : V A v) (dq : V A l) :
    D A (fun a => Chart B.toSets R I J U δ L (u a) (v a) (l a)) := by
  unfold Chart
  apply D.ex
  apply D.ex
  refine ((V.last _).up.mem do'.up.up).and (((V.last _).mem dq.up.up).and
    (D.and ?_ (dCopies L (V.last _).up (V.last _))))
  apply D.all
  refine ((V.last _).mem (V.const I)).imp ?_
  apply D.all
  exact ((V.last _).mem (V.const J)).imp
    ((dSeen R dx.up.up.up.up (V.last _).up.up.up (V.last _).up (V.last _)).iff
      (((V.last _).up.mem (V.const U)).and (atD (V.const δ) (V.last _).up (V.last _))))

include z
theorem chart_iff (cr : CodesRed M C R) (hd : M.Map δ U K) (hx : tuple M C I x)
    (hy : Quotient M C J H Y) (ho : M.mem o Y) :
    Chart M R I J U δ L x o q ↔ Normal M I J U δ L x o q := by
  apply exists_congr
  intro y
  apply exists_congr
  intro r
  apply and_congr_right
  intro m
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro a'
  apply forall_congr'
  intro j
  apply forall_congr'
  intro b'
  exact iff_congr (seen_iff z cr hx (orbit_tuple hy ho m) a' b')
    (and_congr_right (fun t => z.graph_iff hd t))

theorem normal_unique (hj : KF M J) (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (sur : M.Onto δ U K)
    (ha : action M C J b H) (ind : Induced M H K L F)
    (hy : Quotient M C J H Y) (ho : M.mem o Y)
    (hq : Quotient M C L F Q) (m : M.mem q Q) (n : M.mem q' Q)
    (u : Normal M I J U δ L x o q) (v : Normal M I J U δ L x o q') : q = q' := by
  have lj : M.sub L J := fun _ t => ((hl _).mp t).1
  obtain ⟨_,_,oy,qr,pat,c⟩ := u
  obtain ⟨_,_,oy',qr',pat',c'⟩ := v
  have a' := (copies_iff z lj (orbit_tuple hy ho oy).1 (orbit_tuple hq m qr).1).mp c
  have b' := (copies_iff z lj (orbit_tuple hy ho oy').1 (orbit_tuple hq n qr').1).mp c'
  exact normalized_residual z hj hu hk hl sur ha ind hy ho hq m n oy oy' pat pat'
    qr qr' (fun _ t => (a' _ t).symm) (fun _ t => (b' _ t).symm)

theorem normal_compare {x' : M.obj} (hj : KF M J) (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (hd : M.Map δ U K)
    (ag : action M C I a G) (ha : action M C J b H) (ind : Induced M H K L F)
    (hy : Quotient M C J H Y) (ho : M.mem o Y) (distinct : ∀ y, M.mem y o → M.InjOn y J)
    (hq : Quotient M C L F Q) (m : M.mem q Q)
    (hg : M.mem g G) (e : ∀ i, M.mem i I → M.app x' i = M.app x (M.app g i))
    (u : Normal M I J U δ L x o q) (v : Normal M I J U δ L x' o q) :
    (∀ i, M.mem i I → (M.mem i U ↔ M.mem (M.app g i) U)) ∧
    ∃ h, M.mem h H ∧ (∀ j, M.mem j L → M.app h j = j) ∧
      ∀ i, M.mem i U → M.app δ (M.app g i) = M.app h (M.app δ i) := by
  have lj : M.sub L J := fun _ t => ((hl _).mp t).1
  obtain ⟨_,_,_,af⟩ := z.induced_action ha hk hl ind
  obtain ⟨_,_,oy,qr,pat,c⟩ := u
  obtain ⟨_,_,oy',qr',pat',c'⟩ := v
  have a' := (copies_iff z lj (orbit_tuple hy ho oy).1 (orbit_tuple hq m qr).1).mp c
  have b' := (copies_iff z lj (orbit_tuple hy ho oy').1 (orbit_tuple hq m qr').1).mp c'
  exact compare_marks ag ha hg hu hk lj hd ind e (centered z hj ha hy ho oy) oy'
    (distinct _ oy) (fun _ t => (a' _ t).symm) (fun _ t => (b' _ t).symm)
    (centered z (z.restricted_KF hj lj) af hq m qr') qr pat pat'

end IU874.PermJoin
