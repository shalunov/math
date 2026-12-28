import VisibleRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r X I p z i n o b t : ZFSet.{u}}
    (w : IsPair P V f r R)

def ActiveRecord (M O p z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ y ∈ M, z = pair i y ∧ ∃ q ∈ M, ∃ d ∈ M, y = pair q d ∧ pair p q ∈ O

def AtLevel (M h z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ c ∈ M, h = pair i c ∧ ∃ o ∈ M, ∃ n ∈ M, c = pair o n ∧
    ∃ y ∈ M, z = pair i y ∧ ∃ q ∈ M, ∃ d ∈ M, y = pair q d ∧
    ∃ b ∈ M, ∃ e ∈ M, d = pair b e ∧ ∃ t ∈ M, e = pair o t ∧ Width M b n

def RecordLevels (M I : ZFSet.{u}) := prod I (prod (opens M) omega)

def CompatibleRow (R : InternalForcing M) (I X : ZFSet.{u}) :=
  X ⊆ prod I R.carrier ∧ ∀ i x y, pair i x ∈ X → pair i y ∈ X →
    ∀ z ∈ R.carrier, pair z x ∈ R.orderCode → pair z y ∈ R.orderCode → x = y

theorem active_entry {x q d}
    (h : ActiveRecord M P.orderCode p (pair i x)) (e : x = pair q d) :
    pair p q ∈ P.orderCode := by
  obtain ⟨_,_,_,_,s,_,_,_,_,m,b⟩ := h
  exact (pair_inj.mp (e.symm.trans ((pair_inj.mp s).2.trans m))).1.symm ▸ b

theorem read_level {x q d v j}
    (h : AtLevel M (pair i (pair o n)) (pair j x)) (e : x = pair q (tuple b v d)) :
    i = j ∧ o = v ∧ Width M b n := by
  obtain ⟨_,_,_,_,r,_,_,_,_,s,_,_,t,_,_,_,_,y,_,_,_,_,g,_,_,k,a⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  obtain ⟨rfl,rfl⟩ := pair_inj.mp s
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (e.symm.trans y)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  exact ⟨rfl,(pair_inj.mp k).1.symm,a⟩

include B w in
theorem reaches_level (im : I ∈ M) (u : z ∈ prod I R.carrier) :
    ∃ h ∈ RecordLevels M I, AtLevel M h z := by
  obtain ⟨i,s,p,m,rfl⟩ := mem_prod.mp u
  obtain ⟨q,b,o,t,a⟩ := w.entry ⟨p,m⟩
  have bm := (fin_mem.mp a.bits).2.1
  have om := (fin_mem.mp a.pos).2.1
  have tm := (fin_mem.mp a.neg).2.1
  obtain ⟨n,j,h⟩ := B.width bm (finite_domain (fin_mem.mp a.bits).2.2)
  have nm := B.transitive B.nat j
  have y := B.space.pairing om tm
  exact ⟨_,pair_mem_prod.mpr ⟨s,pair_mem_prod.mpr ⟨a.pos,j⟩⟩,i,B.transitive im s,
    _,B.space.pairing om nm,rfl,o,om,n,nm,rfl,_,R.down R.carrier_mem m,rfl,q,
    P.down P.carrier_mem a.base,_,B.space.pairing bm y,a.code,_,bm,_,y,rfl,_,tm,rfl,h⟩

include w in
theorem active_decomposition (h : Above P R) (u : CompatibleRow R I X)
    (sz : z ∈ X) (p : P.Conditions)
    (l : AtLevel M (pair i (pair o n)) z) (a : ActiveRecord M P.orderCode p.val z) :
    ∃ y b t, z = pair i y ∧ Width M b n ∧
      Entry P V f r (pair p.val (tuple b o t)) p.val b o t ∧
      pair (pair p.val (tuple b o t)) y ∈ R.orderCode := by
  obtain ⟨j,_,y,m,rfl⟩ := mem_prod.mp (u.1 sz)
  let x : R.Conditions := ⟨y,m⟩
  obtain ⟨q,b,v,t,e⟩ := w.entry x
  obtain ⟨rfl,rfl,k⟩ := read_level l e.code
  have pq := active_entry a e.code
  obtain ⟨x',s,t'⟩ := h.move x ⟨_,e.base⟩ p _ e.code pq
  obtain ⟨p',b',o',t'',g⟩ := w.entry x'
  have eq := t'.symm.trans g.code
  simp only [tuple,pair_inj] at eq
  obtain ⟨e₁,e₂,e₃,e₄⟩ := eq
  subst p' b' o' t''
  exact ⟨y,b,t,rfl,k,⟨p.property,g.bits,g.pos,g.neg,rfl,g.func,g.past,g.apart⟩,
    show pair (pair p.val (tuple b o t)) x.val ∈ R.orderCode from t' ▸
      (show pair x'.val x.val ∈ R.orderCode from s)⟩

end IU1634.Internal
