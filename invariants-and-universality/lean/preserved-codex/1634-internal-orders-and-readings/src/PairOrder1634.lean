import PairTests1634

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

variable {P R : InternalForcing M} {V f r : ZFSet.{u}}

structure IsPair (P : InternalForcing M) (V f r : ZFSet.{u}) (R : InternalForcing M) : Prop where
  carrier : R.carrier = relation P.carrier (records M V) (Permits M ∅ one f r)
  order : ∀ p q : R.Conditions, R.le p q ↔ PairLe M P.orderCode p.val q.val

theorem pair_order (U : Space M) (P : InternalForcing M)
    (hw : omega ∈ M) (hv : V ∈ M) (hb : digits.{u} ∈ M) (hf : f ∈ M) (hr : r ∈ M) :
    ∃ R, IsPair P V f r R := by
  have w := ((two hf hr).cons (U.down hb one_digit)).cons (U.down hb zero_digit)
  have hm := records_in U hw hv hb
  have v := (w.cons hm).cons P.carrier_mem
  let C := relation P.carrier (records M V) (Permits M ∅ one f r)
  have hC : C ∈ M := relation_mem U P.carrier_mem hm w
    (permitsTest U (parameter v 2).up.up (parameter v 3).up.up
      (parameter v 4).up.up (parameter v 5).up.up Slot.new.up Slot.new)
  have a := two P.order_mem hv
  have b := (a.cons hC).cons hC
  have hO : relation C C (PairLe M P.orderCode) ∈ M :=
    relation_mem U hC hC a (pairTest U (parameter b 2).up.up Slot.new.up Slot.new)
  have self (x) (hx : x ∈ C) : PairLe M P.orderCode x x := by
    obtain ⟨_,p,hp,d,hd,rfl,_⟩ := mem_sep.mp hx
    have u := U.down P.carrier_mem hp
    have i := U.down hm hd
    exact ⟨_,u,_,i,_,u,_,i,rfl,rfl,P.refl ⟨_,hp⟩,record_self U hd⟩
  have tr (x) (_ : x ∈ C) (y) (_ : y ∈ C) (z) (_ : z ∈ C)
      (h : PairLe M P.orderCode x y) (k : PairLe M P.orderCode y z) :
      PairLe M P.orderCode x z :=
    compose_pairs (fun _ _ _ _ _ _ i j => ⟨order_mid P i.1 j.1,record_trans i.2 j.2⟩) h k
  exact ⟨orderIn U hC hO self tr,rfl,order_read U hC hO self tr⟩

def Stable (P : InternalForcing M) (f : ZFSet.{u}) :=
  ∀ (q p : P.Conditions), P.le q p → ∀ t a,
    pair (pair p.val t) a ∈ f → pair (pair q.val t) a ∈ f

theorem IsPair.above (U : Space M) (h : IsPair P V f r R) (hs : Stable P f) : Above P R := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have hx := (congrArg (fun C => x.val ∈ C) h.carrier).mp x.property
    obtain ⟨_,p,hp,d,_,e,b,hb,i,hi,j,hj,hd,_⟩ := mem_sep.mp hx
    subst d
    exact ⟨⟨p,hp⟩,_,U.pairing hb (U.pairing hi hj),e⟩
  · intro x y p q d s hx hy l
    obtain ⟨p',_,d',_,q',_,s',_,ex,ey,u,_⟩ := (h.order x y).mp l
    obtain ⟨a,_⟩ := pair_inj.mp (ex.symm.trans hx)
    obtain ⟨b,_⟩ := pair_inj.mp (ey.symm.trans hy)
    subst p'; subst q'
    exact u
  intro x p q d hx l
  have k := x.property
  rw [hx,h.carrier,rel_mem] at k
  obtain ⟨_,hd,b,hb,i,hi,j,hj,eq,hf,hp,ha⟩ := k
  have dm : d ∈ M := eq.symm ▸ U.pairing hb (U.pairing hi hj)
  have y : pair q.val d ∈ R.carrier := by
    rw [h.carrier,rel_mem]
    refine ⟨q.property,hd,_,hb,_,hi,_,hj,eq,hf,?_,ha⟩
    intro n hn m hm t ht e
    obtain ⟨a,a',u,v⟩ := hp n hn m hm t ht e
    exact ⟨a,a',hs q p l _ _ u,v⟩
  exact ⟨⟨_,y⟩,(h.order _ _).mpr ⟨_,U.down P.carrier_mem q.property,_,dm,
    _,U.down P.carrier_mem p.property,_,dm,rfl,hx,l,record_self U hd⟩,rfl⟩

theorem IsPair.empty (h : IsPair P V f r R) (hw : omega ∈ M) (p : P.Conditions) :
    pair p.val (tuple ∅ ∅ ∅) ∈ R.carrier := by
  have z := P.down hw omega_zero
  have k (X : ZFSet.{u}) : ∅ ∈ fin M X := fin_mem.mpr ⟨null_sub _,z,is_blank omega_zero z⟩
  rw [h.carrier,rel_mem]
  exact ⟨p.property,pair_mem_prod.mpr ⟨k _,pair_mem_prod.mpr ⟨k _,k _⟩⟩,
    _,z,_,z,_,z,rfl,fun _ _ _ _ _ _ e => (notMem_empty _ e).elim,
    fun _ _ _ _ _ _ e => (notMem_empty _ e).elim,fun _ _ _ _ _ _ _ _ e => (notMem_empty _ e).elim⟩


end IU1634.Internal
