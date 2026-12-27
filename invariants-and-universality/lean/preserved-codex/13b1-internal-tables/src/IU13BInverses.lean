import IU13BReassemble

/-! Two inverse laws for generics, using the literal projections of the
monograph triple and the original set codes. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
  {D : Z}
variable {c : seconds (extension P K) ∈ extension P K}
  {o : comparisons (extension P K) F ∈ extension P K}
  {J : Set (quotient (extension_transitive P K) c o).Conditions}

theorem in_lift {L : Set Second} {p : R} (h : p ∈ (stock A B U V).pool) :
    p ∈ liftFilter (combineFilter (hc := hc) (ho := ho) K L) ↔
      Carries P K p.a ∧ p.b ∈ L :=
  ⟨fun ⟨_,k⟩ => (combine_iff h).mp k,fun k => ⟨h,(combine_iff h).mpr k⟩⟩

theorem projection_left (H : ModelsSeparation M) (hg : Generic P K) (u : Align P K F)
    (hj : Generic (quotient (extension_transitive P K) c o) J) :
    project P (liftFilter (combineFilter (hc := hc) (ho := ho) K (decoded J))) = K := by
  ext a
  constructor
  · rintro ⟨p,h,l⟩
    have k := ((in_lift (hc := hc) (ho := ho) h.choose).mp h).1
    exact hg.upward k.choose_spec ((A.order _ _).mpr l)
  · intro ka
    obtain ⟨b,hb⟩ := decoded_nonempty hj
    obtain ⟨p,k,rfl⟩ := legal_to A B U H hg u hb.choose
    obtain ⟨q,kq,e⟩ := extract A ka
    obtain ⟨t,kt,x,y⟩ := combine A hg k kq
    let z : R := ⟨t,p.b,fun _ h => stronger x (p.ok _ h)⟩
    have hz : z ∈ (stock A B U V).pool := kt.choose
    exact ⟨z,(in_lift hz).mpr ⟨kt,hb⟩,by rw [← e]; exact graph_ext.mpr y⟩

theorem projection_right (H : ModelsSeparation M) (hg : Generic P K) (u : Align P K F)
    (J : Set (quotient (extension_transitive P K) c o).Conditions) :
    encoded (extension_transitive P K) c o
      (imageFilter (liftFilter (combineFilter (hc := hc) (ho := ho) K (decoded J)))) = J := by
  ext a
  obtain ⟨_,l⟩ := a
  obtain ⟨b,rfl⟩ := mem_range.mp l
  rw [encoded_iff b.property]
  constructor
  · rintro ⟨p,h,e⟩
    have t := ((in_lift (hc := hc) (ho := ho) h.choose).mp h).2
    change p.b = b.val at e
    rw [e] at t
    exact t.choose_spec
  · intro j
    obtain ⟨p,k,e⟩ := legal_to A B U H hg u b.property
    have hp : p ∈ (stock A B U V).pool := k.choose
    have d : p.b ∈ decoded J := by rw [e]; exact ⟨b.property,j⟩
    exact ⟨p,(in_lift hp).mpr ⟨k,d⟩,e⟩

theorem restore_triple (H : ModelsCuts M) {G : Set (poset number P hc ho).Conditions}
    (hg : Generic (poset number P hc ho) G) :
    combineFilter (project P (liftFilter G)) (imageFilter (liftFilter G)) = G := by
  let L := liftFilter G
  have f := generic_meets B H U.omega_mem hg
  ext a
  obtain ⟨_,w⟩ := a
  obtain ⟨p,rfl⟩ := mem_range.mp w
  rw [combine_iff p.property]
  constructor
  · rintro ⟨⟨_,q,hq,d⟩,r,hr,e⟩
    change r.b = p.val.b at e
    have test : p.val.Test f.stream := by
      have t := f.test hr
      refine ⟨?_,fun x y h => f.assigned hq x y ((graph_ext.mp d) x y h),?_⟩
      · rw [← e]; exact t.1
      · rw [← e]; exact t.2.2
    exact ((f.member_iff p.property).mpr test).choose_spec
  · intro h
    have hp : p.val ∈ L := ⟨p.property,h⟩
    exact ⟨⟨p.property,p.val,hp,fun _ k => k⟩,p.val,hp,rfl⟩

end IU13B.Factor
