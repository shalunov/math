import SignedSyntax1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
variable (U : Space M) {P R : InternalForcing M} {S V K O H x y z : ZFSet.{u}}

structure IsStage (P : InternalForcing M) (S V K O H : ZFSet.{u})
    (R : InternalForcing M) : Prop where
  cond : ∀ x, x ∈ R.carrier ↔ StageCode M P.carrier S V K O H x
  order : ∀ p q : R.Conditions, R.le p q ↔ FullLe M P.orderCode p.val q.val

theorem order_mid (P : InternalForcing M) (h : pair x y ∈ P.orderCode)
    (k : pair y z ∈ P.orderCode) : pair x z ∈ P.orderCode := by
  obtain ⟨hx,hy⟩ := pair_mem_prod.mp (P.order_sub h)
  have hz := (pair_mem_prod.mp (P.order_sub k)).2
  exact P.trans (p := ⟨x,hx⟩) (q := ⟨y,hy⟩) (r := ⟨z,hz⟩) h k

theorem full_trans (P : InternalForcing M)
    (h : FullLe M P.orderCode x y) (k : FullLe M P.orderCode y z) :
    FullLe M P.orderCode x z :=
  compose_pairs (fun _ _ _ _ _ _ a b =>
    ⟨order_mid P a.1 b.1,data_trans a.2 b.2⟩) h k

include U in
theorem stage_order (P : InternalForcing M)
    (hs : S ∈ M) (hv : V ∈ M) (hk : K ∈ M) (hz : (∅ : ZFSet.{u}) ∈ M)
    (ho : O ∈ M) (hh : H ∈ M) : ∃ R, IsStage P S V K O H R := by
  obtain ⟨C,hC,h⟩ := stageSet U hs hv hk hz ho hh P.carrier_mem
  have w := two P.order_mem hv
  have v := (w.cons hC).cons hC
  have r : relation C C (FullLe M P.orderCode) ∈ M :=
    relation_mem U hC hC w (fullLeTest U (parameter v 2).up.up Slot.new.up Slot.new)
  have self (x) (hx : x ∈ C) : FullLe M P.orderCode x x := by
    obtain ⟨p,hp,g,⟨d,hd,e,he,rfl,_⟩,a,ha,rfl,_⟩ := (h _).mp hx
    have gm := U.pairing hd he
    have pm := U.down P.carrier_mem hp
    have dm := U.pairing gm ha.1
    exact ⟨_,pm,_,dm,_,pm,_,dm,rfl,rfl,P.refl ⟨_,hp⟩,
      _,gm,_,ha.1,_,gm,_,ha.1,rfl,rfl,
      ⟨d,hd,e,he,d,hd,e,he,rfl,rfl,fun _ h => h,fun _ _ _ _ => Iff.rfl⟩,fun _ h => h⟩
  let tr := fun x (_ : x ∈ C) y (_ : y ∈ C) z (_ : z ∈ C) =>
    fun m : FullLe M P.orderCode x y => fun n : FullLe M P.orderCode y z => full_trans P m n
  exact ⟨orderIn U hC r self tr,h,fun x y => order_read U hC r self tr x y⟩

theorem is_blank {k : ZFSet.{u}} (hk : ∅ ∈ k) (hz : (∅ : ZFSet.{u}) ∈ M) :
    Small M k ∅ :=
  ⟨_,hk,_,hz,empty_func _,fun _ _ _ h => (notMem_empty _ h).elim⟩

theorem null_sub (X : ZFSet.{u}) : (∅ : ZFSet.{u}) ⊆ X := fun _ h => (notMem_empty _ h).elim

theorem locked_blank (P : InternalForcing M) (h : IsLocked M S V K P)
    (hv : ∅ ∈ V) (hk : ∅ ∈ K) (hz : (∅ : ZFSet.{u}) ∈ M) :
    pair (pair ∅ ∅) (pair ∅ ∅) ∈ P.carrier := by
  have row {k} (e : ∅ ∈ k) : Row M S V k (pair ∅ ∅) :=
    ⟨_,hz,_,hz,rfl,null_sub _,is_blank e hz,null_sub _,fun _ t => (notMem_empty _ t).elim⟩
  exact (h.cond _).mpr ⟨_,_,rfl,row hv,row hk,_,hz,_,hz,⟨_,hz,rfl⟩,⟨_,hz,rfl⟩,null_sub _⟩

theorem stage_blank (h : IsStage P S V K O H R) (hk : ∅ ∈ K)
    (hz : (∅ : ZFSet.{u}) ∈ M) (p : P.Conditions) :
    pair p.val (pair (pair ∅ ∅) ∅) ∈ R.carrier := by
  refine (h.cond _).mpr ⟨_,p.property,_,⟨_,hz,_,hz,rfl,null_sub _,is_blank hk hz,null_sub _,
    fun _ t => (notMem_empty _ t).elim⟩,_,⟨hz,null_sub _,is_blank hk hz⟩,rfl,?_⟩
  exact fun _ _ _ _ t => (notMem_empty _ t).elim

end IU1634.Internal
