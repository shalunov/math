import TableName1634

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

variable {P R : InternalForcing M} {V f r : ZFSet.{u}} (U : Space M)
    (h : IsPair P V f r R)

structure Entry (P : InternalForcing M) (V f r x p b i j : ZFSet.{u}) : Prop where
  base : p ∈ P.carrier
  bits : b ∈ bitSets M V
  pos : i ∈ opens M
  neg : j ∈ negs M V
  code : x = pair p (tuple b i j)
  func : Functional M b
  past : Past M f r p (tuple b i j) j
  apart : Apart M ∅ one b i j

include h in
theorem IsPair.entry (x : R.Conditions) :
    ∃ p b i j, Entry P V f r x.val p b i j := by
  have k := (congrArg (fun C => x.val ∈ C) h.carrier).mp x.property
  obtain ⟨_,p,hp,d,hd,ex,b,_,i,_,j,_,e,a,l,m⟩ := mem_sep.mp k
  subst d
  obtain ⟨hb,t⟩ := pair_mem_prod.mp hd
  obtain ⟨hi,hj⟩ := pair_mem_prod.mp t
  exact ⟨_,_,_,_,hp,hb,hi,hj,ex,a,l,m⟩

variable {p b i j c : ZFSet.{u}} {x : R.Conditions}

include U in
theorem Entry.increase (a : Entry P V f r x.val p b i j)
    (hc : c ∈ bitSets M V) (sub : b ⊆ c) (fc : Functional M c) :
    Entry P V f r (pair p (tuple c i j)) p c i j := by
  have hi := (fin_mem.mp a.pos).2.1
  have hj := (fin_mem.mp a.neg).2.1
  have e : RecordLe M (tuple c i j) (tuple b i j) :=
    ⟨_,(fin_mem.mp hc).2.1,_,U.pairing hi hj,_,(fin_mem.mp a.bits).2.1,_,U.pairing hi hj,
      rfl,rfl,sub,_,hi,_,hj,_,hi,_,hj,rfl,rfl,fun _ k => k,fun _ k => k⟩
  refine ⟨a.base,hc,a.pos,a.neg,rfl,fc,?_,?_⟩
  · intro n hn m hm t ht k
    obtain ⟨v,hv,l,q,hq,g,lq,z⟩ := a.past n hn m hm t ht k
    exact ⟨_,hv,l,_,hq,g,record_trans e lq,z⟩
  intro n hn m hm t ht y hy k l
  obtain ⟨d,hd,u,hu,w,hw,z,v,hv,o,s,hs,ne,hit⟩ := a.apart n hn m hm t ht y hy k l
  exact ⟨_,hd,_,hu,_,hw,z,_,hv,o,_,hs,ne,sub hit⟩

include h U in
theorem IsPair.step (a : Entry P V f r x.val p b i j)
    (hc : c ∈ bitSets M V) (sub : b ⊆ c) (fc : Functional M c) :
    ∃ y : R.Conditions, R.le y x ∧ Entry P V f r y.val p c i j := by
  have hi := (fin_mem.mp a.pos).2.1
  have hj := (fin_mem.mp a.neg).2.1
  have hm := (fin_mem.mp hc).2.1
  have hn := (fin_mem.mp a.bits).2.1
  have hp := U.down P.carrier_mem a.base
  have hv := U.pairing hi hj
  have d := Entry.increase U a hc sub fc
  have k : pair p (tuple c i j) ∈ R.carrier := by
    rw [h.carrier,rel_mem]
    exact ⟨a.base,pair_mem_prod.mpr ⟨hc,pair_mem_prod.mpr ⟨a.pos,a.neg⟩⟩,
      _,hm,_,hi,_,hj,rfl,fc,d.past,d.apart⟩
  exact ⟨⟨_,k⟩,(h.order _ _).mpr ⟨_,hp,_,U.pairing hm hv,_,hp,_,U.pairing hn hv,rfl,a.code,
    P.refl ⟨_,a.base⟩,_,hm,_,hv,_,hn,_,hv,rfl,rfl,sub,
    _,hi,_,hj,_,hi,_,hj,rfl,rfl,fun _ t => t,fun _ t => t⟩,d⟩

include h U in
theorem IsPair.put (hw : omega ∈ M) (hv : V ∈ M) (hb : digits.{u} ∈ M)
    (a : Entry P V f r x.val p b i j)
    {t d} (ht : t ∈ prod V omega) (hd : d ∈ digits) (fresh : ∀ y, pair t y ∉ b) :
    ∃ y : R.Conditions, R.le y x ∧ Entry P V f r y.val p (insert (pair t d) b) i j := by
  have m := U.pairing (U.down (U.prod hv hw) ht) (U.down hb hd)
  obtain ⟨sub,hm,l⟩ := fin_mem.mp a.bits
  refine IsPair.step U h a (fin_mem.mpr ⟨?_,insert_in U m hm,small_insert U hw omega_closed m l⟩)
    (fun _ => mem_insert_of_mem _) ?_
  · intro z hz
    exact (mem_insert_iff.mp hz).elim (fun e => e.symm ▸ pair_mem_prod.mpr ⟨ht,hd⟩) (fun s => sub s)
  intro u hu y hy z hz e e'
  rcases mem_insert_iff.mp e with w|w <;> rcases mem_insert_iff.mp e' with k|k
  · exact (pair_inj.mp w).2.trans (pair_inj.mp k).2.symm
  · exact (fresh z ((pair_inj.mp w).1 ▸ k)).elim
  · exact (fresh y ((pair_inj.mp k).1 ▸ w)).elim
  exact a.func u hu y hy z hz w k


end IU1634.Internal
