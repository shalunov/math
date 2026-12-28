import ClosedRead1634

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
    {a b c t O H : ZFSet.{u}} {G : Set R.Conditions}

include B in
theorem left_filter (J : IsProduct Q P R) (g : Generic R G) :
    ∃ H ∈ extension R G, ∀ x, x ∈ H ↔ ∃ q ∈ J.left G, q.val = x := by
  let L := relation Q.carrier R.carrier (fun q r => ∃ p ∈ M, r = pair q p)
  have m : L ∈ M := B.rel Q.carrier_mem R.carrier_mem (by internal_def)
  obtain ⟨σ,s⟩ := read_set R B.axioms Q.carrier_mem m
  refine ⟨_,reads_mem R s,fun x => ?_⟩
  rw [s.2.2 g]
  constructor
  · rintro ⟨_,r,t,l⟩
    obtain ⟨q,p,rfl⟩ := J.unpack r
    obtain ⟨_,_,_,_,e⟩ := rel_mem.mp l
    exact ⟨q,⟨p,t⟩,(pair_inj.mp e).1⟩
  rintro ⟨q,⟨p,e⟩,rfl⟩
  exact ⟨q.property,_,e,rel_mem.mpr ⟨q.property,(J.pack q p).property,
    _,P.down P.carrier_mem p.property,rfl⟩⟩

include B in
theorem cohen_index (v : StepBound M a b) (w : IsCohen M (prod b omega) omega Q)
    (g : Generic R G) (H : Set Q.Conditions)
    (m : ∃ D ∈ extension R G, ∀ x, x ∈ D ↔ ∃ q ∈ H, q.val = x)
    (rd : ∀ x ∈ extension R G, x ⊆ omega →
      ∃ S ∈ M, S ⊆ prod omega Q.carrier ∧ Below M S omega ∧ Decodes Q H S x) :
    RealIndex R G b := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension R g B.axioms.basic
  have k := v.square B
  obtain ⟨Y,y,⟨f,fm,i⟩,l⟩ := v.countable B (B.space.prod B.nat Q.carrier_mem)
    (k.mul B B.nat Q.carrier_mem (k.omega_le B) (v.cohen_size B w))
  obtain ⟨X,z⟩ := u.power (inc B.nat)
  obtain ⟨D,dm,t⟩ := m
  obtain ⟨F,j,h⟩ := index_subsets u z (inc y) (inc k.mem) (inc B.nat) k.inf.1.1
    ⟨f,inc fm,i⟩ dm (by
      intro x b
      obtain ⟨e,p⟩ := (z.2 _).mp b
      obtain ⟨S,sm,sub,r,a⟩ := rd x e p
      refine ⟨S,(l S).mpr ⟨sm,sub,r⟩,fun n hn => (a n hn).trans ⟨?_,?_⟩⟩
      · exact fun ⟨q,qh,b⟩ => ⟨_,(t _).mpr ⟨q,qh,rfl⟩,b⟩
      rintro ⟨s,l,r⟩
      obtain ⟨q,qh,rfl⟩ := (t _).mp l
      exact ⟨q,qh,r⟩)
  obtain ⟨τ,tm,tn,rfl⟩ := (mem_extension R G _).mp j
  refine ⟨τ,tm,tn,?_,fun _ _ _ => func_single h.1,h.2⟩
  intro σ sm sn sub
  obtain ⟨j,a,_⟩ := h.1.2 _ ((z.2 _).mpr
    ⟨(mem_extension R G _).mpr ⟨σ,sm,sn,rfl⟩,sub⟩)
  exact ⟨j,(pair_mem_prod.mp (h.1.1 a)).2,a⟩

include B in
theorem plain_index (v : Levels M l a b c t) (D : Plain M a b c)
    {G : Set D.full.Conditions} (g : Generic D.full G) : RealIndex D.full G b := by
  obtain ⟨S,U⟩ := product_exists D.locked D.add B.space
  have k := (v.steps B).2.1
  have r := (k.square B).rank D.add.carrier_mem (k.cohen_size B D.reals)
  apply cohen_index B k D.reals g (D.last.left G) (left_filter B D.last g)
  intro x m i
  have p := transpose_subsets B D.last U g B.nat m i
  have z := (plain_closed B v D).read B U (transpose_generic B D.last U g) D.reals r p
  rw [transpose_right D.last U] at z
  exact z

include B in
theorem plain_continuum (v : Levels M l a b c t) (D : Plain M a b c)
    {G : Set D.full.Conditions} (g : Generic D.full G) : PowerSize (extension D.full G) omega b :=
  (bank_iff B.axioms g v.second.1 (D.bank g)).mpr (plain_index B v D g)

end IU1634.Internal
