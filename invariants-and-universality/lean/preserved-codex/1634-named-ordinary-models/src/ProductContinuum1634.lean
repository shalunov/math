import LeastIndex1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M}

include B in
theorem right_filter (J : IsProduct P Q R) {G : Set R.Conditions} (g : Generic R G) :
    ∃ H ∈ extension R G, ∀ x, x ∈ H ↔ ∃ q ∈ J.right G, q.val = x := by
  let F := relation Q.carrier R.carrier (fun x r => ∃ p ∈ M, r = pair p x)
  have fm : F ∈ M := B.rel Q.carrier_mem R.carrier_mem (by internal_def)
  obtain ⟨τ,h⟩ := read_set R B.axioms Q.carrier_mem fm
  refine ⟨_,reads_mem R h,fun x => ?_⟩
  rw [h.2.2 g]
  constructor
  · rintro ⟨_,r,hr,t⟩
    obtain ⟨p,q,rfl⟩ := J.unpack r
    obtain ⟨_,_,_,_,a⟩ := rel_mem.mp t
    exact ⟨q,⟨p,hr⟩,(pair_inj.mp a).2⟩
  rintro ⟨q,⟨p,hr⟩,rfl⟩
  exact ⟨q.property,_,hr,rel_mem.mpr ⟨q.property,(J.pack p q).property,
    _,P.down P.carrier_mem p.property,rfl⟩⟩

variable {a b c t : ZFSet.{u}} (v : Levels M l a b c t)
    (D : FirstStages M a c t) {G : Set D.full.Conditions}

include B v in
theorem first_real_index (g : Generic D.full G) : RealIndex D.full G c := by
  obtain ⟨Y,hy,⟨f,hf,i⟩,all⟩ := real_codes B v D g
  obtain ⟨H,hm,w⟩ := right_filter B D.m3 g
  have u := generic_space B.axioms g
  have inc := stock_in_extension D.full g B.axioms.basic
  obtain ⟨X,z⟩ := u.power (inc B.nat)
  obtain ⟨F,m,k⟩ := index_subsets u z (inc hy) (inc v.third.1) (inc B.nat)
    v.third.2.1.2.1.1 ⟨f,inc hf,i⟩ hm (by
      intro x h
      obtain ⟨S,s,r⟩ := all _ ((z.2 _).mp h).1
      refine ⟨_,s,fun n j => (r n j).trans ⟨?_,?_⟩⟩
      · exact fun ⟨q,hq,e⟩ => ⟨_,(w _).mpr ⟨q,hq,rfl⟩,e⟩
      rintro ⟨y,a,b⟩
      obtain ⟨q,hq,rfl⟩ := (w _).mp a
      exact ⟨q,hq,b⟩)
  obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension D.full G F).mp m
  refine ⟨τ,ht,hn,?_,fun _ _ _ => func_single k.1,k.2⟩
  intro σ hs hs' sub
  have l := (mem_extension D.full G _).mpr ⟨σ,hs,hs',rfl⟩
  obtain ⟨j,a,_⟩ := k.1.2 _ ((z.2 _).mpr ⟨l,sub⟩)
  exact ⟨j,(pair_mem_prod.mp (k.1.1 a)).2,a⟩

include B v in
theorem first_continuum (g : Generic D.full G) : PowerSize (extension D.full G) omega c :=
  (bank_iff B.axioms g v.third.1 (D.bank g)).mpr (first_real_index B v D g)

include B v in
theorem first_higher_remaining (g : Generic D.full G) :
    let N := extension D.full G
    (Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c) ↔
      NoCollapse D.full G b ∧ NoCollapse D.full G c :=
  (first_arithmetic_remaining B v D g).trans
    (and_congr_right fun _ => and_iff_left (first_real_index B v D g))

end IU1634.Internal
