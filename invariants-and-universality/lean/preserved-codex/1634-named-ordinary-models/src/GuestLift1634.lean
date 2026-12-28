import TailColors1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {G : Set R.Conditions}
  {V r X I c Y : ZFSet.{u}} {holds : ZFSet.{u} → Prop}

def IndexedBy (I V Y H : ZFSet.{u}) (test : ZFSet.{u} → Prop) :=
  IsFunc (prod I omega) V H ∧ ∀ i ∈ I, i ∈ Y ↔
    ∃ n ∈ omega, ∃ a ∈ V, pair (pair i n) a ∈ H ∧ test a

include B in
theorem guest_lift (w : TailLaw P R G X holds) (g : Generic R G) (v : Square M V)
    (k : Roster M V X r) (d : Square M c) (u : AtMost M c R.carrier)
    (m : AtMost M c I) (y : Y ∈ extension R G) :
    ∃ H ∈ extension P (restrictFilter P G), IndexedBy I V Y H (Accepted X r holds) := by
  obtain ⟨σ,sm,sn,rfl⟩ := (mem_extension R G Y).mp y
  obtain ⟨T,e⟩ := entries_exist B R m.1 sm sn
  obtain ⟨Z,z,b,_,hit⟩ := row_selector B (P := R) d m u e.mem (fun _ _ _ _ => e.down)
  obtain ⟨L,lm,l,eq⟩ := tail_colors B w v k m.1 z b
  have j := w.above.generic B.space g
  have inc := stock_in_extension P j B.axioms.basic
  obtain ⟨D,dm,rd,A,am,F,fm,f,un,all⟩ := active_list B j w.rows m.1 b z
  obtain ⟨p,o,h⟩ := k.blank
  obtain ⟨H,hm,t,read⟩ := number_rows (generic_space B.axioms j) (inc m.1) (inc v.mem) (inc B.nat)
    (inc z.1) am dm fm (inc lm) l f un all o
  have ne {a} (s : Accepted X r holds a) : a ≠ p := by
    rintro rfl
    obtain ⟨_,_,j,_⟩ := s
    exact h _ j
  refine ⟨H,hm,t,?_⟩
  intro i k
  rw [e.hit g _ k,hit g _ k]
  constructor
  · rintro ⟨p,a,q⟩
    obtain ⟨v,s,_⟩ := l.2 _ q
    obtain ⟨act,test⟩ := (eq i k p q v s).mpr a
    obtain ⟨n,c,l'⟩ := (read i k v (ne test)).mpr ⟨_,q,(rd i k _).mpr act,s⟩
    exact ⟨n,c,v,(pair_mem_prod.mp (l.1 s)).2,l',test⟩
  rintro ⟨n,c,v,_,o,test⟩
  obtain ⟨q,i',a,s⟩ := (read i k v (ne test)).mp ⟨n,c,o⟩
  have act := (rd i k _).mp a
  obtain ⟨p,_,rfl⟩ := act.2.1
  let p' : R.Conditions := ⟨p,(pair_mem_prod.mp (b.1 i')).2⟩
  exact ⟨p',(eq i k p' i' v s).mp ⟨act,test⟩,i'⟩

end IU1634.Internal
