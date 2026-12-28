import WidthNet1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {A n k T σ S : ZFSet.{u}}

def RecordsBit (M T n p q : ZFSet.{u}) :=
  ∃ r ∈ M, r = pair p q ∧ pair n r ∈ T

def NetCode (P Q : InternalForcing M) (T n k p S : ZFSet.{u}) :=
  Width M S omega ∧
  (∀ r ∈ M, r ∈ S → RecordsBit M T n p r) ∧
  ∀ u ∈ M, pair u p ∈ P.orderCode → ∀ q ∈ M, q ∈ Q.carrier → Width M q k →
    RecordsBit M T n u q → ∃ r ∈ M, r ∈ S ∧ CompatibleAt M Q.carrier Q.orderCode q r

include J in
theorem records_iff (p : P.Conditions) (q : Q.Conditions) :
    RecordsBit M T n p.val q.val ↔ pair n (J.pack p q).val ∈ T :=
  ⟨fun ⟨_,_,rfl,w⟩ => w,fun w => ⟨_,R.down R.carrier_mem (J.pack p q).property,rfl,w⟩⟩

include J in
theorem net_down (h : Entries R omega σ T) {p u : P.Conditions}
    (l : P.le u p) (sub : S ⊆ Q.carrier) (z : NetCode P Q T n k p.val S) :
    NetCode P Q T n k u.val S := by
  refine ⟨z.1,fun r m s => ?_,fun x xm xp => z.2.2 x xm (order_mid P xp l)⟩
  let q : Q.Conditions := ⟨r,sub s⟩
  exact (records_iff J u q).mpr (h.down (p := J.pack p q) (q := J.pack u q)
    ((J.order _ _ _ _).mpr ⟨l,Q.refl q⟩) ((records_iff J p q).mp (z.2.1 r m s)))

include B J in
theorem code_dense (h : Entries R omega σ T) (w : IsCohen M A omega Q)
    (p : P.Conditions) (n) (hk : k ∈ omega) :
    ∃ u : P.Conditions, P.le u p ∧ ∃ S ∈ M, S ⊆ Q.carrier ∧ NetCode P Q T n k u.val S := by
  obtain ⟨u,l,V,f,b,e⟩ := net_dense B J h w p n hk
  obtain ⟨S,m,s,d⟩ := finite_condition_set B V f
  have g : (S : Set ZFSet.{u}).Finite :=
    (f.image Subtype.val).subset (fun x hx => (d x).mp hx)
  obtain ⟨i,hi,F,hF,o⟩ := B.width m g
  refine ⟨u,l,S,m,s,⟨F,hF,?_,o.2⟩,?_,?_⟩
  · intro x xm xs
    obtain ⟨j,jm,ji,a⟩ := o.1 x xm xs
    exact ⟨j,jm,B.natInfinite.1.1.1 _ hi _ ji,a⟩
  · intro r _ rs
    obtain ⟨q,hq,rfl⟩ := (d _).mp rs
    exact (records_iff J u q).mpr (b q hq)
  intro x _ a q _ y z r
  let t : P.Conditions := ⟨x,(pair_mem_prod.mp (P.order_sub a)).1⟩
  obtain ⟨v,vV,i,j,l⟩ := e t a ⟨q,y⟩ z ((records_iff J t ⟨q,y⟩).mp r)
  exact ⟨_,Q.down Q.carrier_mem v.property,(d _).mpr ⟨v,vV,rfl⟩,
    _,Q.down Q.carrier_mem i.property,i.property,j,l⟩

end IU1634.Internal
