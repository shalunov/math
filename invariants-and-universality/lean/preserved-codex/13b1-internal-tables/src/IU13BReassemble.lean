import IU13BProjectDense

/-! Reassemble the triple generic from any consecutive pair of generic
filters for the actual first forcing and its named quotient. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


def combineFilter {S : Stock} {hc : carrier number S ∈ M} {ho : order number S ∈ M}
    (K : Set P.Conditions) (L : Set Second) : Set (poset number P hc ho).Conditions :=
  {a | ∃ p : R, Carries P K p.a ∧ p.b ∈ L ∧ code number p = a.val}

def decoded {W : Z} {F : C → C} {down : ∀ {x y : Z}, y ∈ W → x ∈ y → x ∈ W}
    {c : seconds W ∈ W} {o : comparisons W F ∈ W}
    (J : Set (quotient down c o).Conditions) : Set Second :=
  {b | ∃ h : Allowed W b, (⟨sndCode b,second_iff.mpr h⟩ : (quotient down c o).Conditions) ∈ J}

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
  {D : Z}
variable {c : seconds (extension P K) ∈ extension P K}
  {o : comparisons (extension P K) F ∈ extension P K}
  {J : Set (quotient (extension_transitive P K) c o).Conditions}

theorem combine_iff {S : Stock} {hc : carrier number S ∈ M} {ho : order number S ∈ M}
    {L : Set Second} {p : R} (hp : p ∈ S.pool) :
    (⟨_,in_carrier number hp⟩ : (poset number P hc ho).Conditions) ∈ combineFilter K L ↔
      Carries P K p.a ∧ p.b ∈ L := by
  constructor
  · rintro ⟨q,k,h,e⟩
    obtain rfl := code_inj number (show code number q = code number p from e)
    exact ⟨k,h⟩
  · exact fun ⟨k,h⟩ => ⟨p,k,h,rfl⟩

theorem decoded_nonempty (hj : Generic (quotient (extension_transitive P K) c o) J) :
    (decoded J).Nonempty := by
  obtain ⟨⟨_,m⟩,l⟩ := hj.nonempty
  obtain ⟨b,rfl⟩ := mem_range.mp m
  exact ⟨_,b.property,l⟩

theorem directed_second (hj : Generic (quotient (extension_transitive P K) c o) J)
    {b t : Second} (l : b ∈ decoded J) (r : t ∈ decoded J) :
    ∃ q ∈ decoded J, q.Ext F b ∧ q.Ext F t := by
  obtain ⟨m,h⟩ := l
  obtain ⟨n,k⟩ := r
  obtain ⟨⟨_,w⟩,a,x,y⟩ := hj.directed h k
  obtain ⟨q,rfl⟩ := mem_range.mp w
  exact ⟨_,⟨q.property,a⟩,(compare_iff q.property m).mp x,(compare_iff q.property n).mp y⟩

theorem reassemble (H : ModelsSeparation M) (sep : Separates M)
    (hg : Generic P K) (u : Align P K F)
    (hj : Generic (quotient (extension_transitive P K) c o) J) :
    Generic (poset number P hc ho) (combineFilter K (decoded J)) := by
  let S := stock A B U V
  constructor
  · obtain ⟨b,hb⟩ := decoded_nonempty hj
    obtain ⟨p,k,rfl⟩ := legal_to A B U H hg u hb.choose
    have hp : p ∈ S.pool := k.choose
    exact ⟨⟨_,in_carrier number hp⟩,p,k,hb,rfl⟩
  · rintro ⟨_,_⟩ ⟨_,_⟩ ⟨p,kp,jp,rfl⟩ ⟨q,kq,jq,rfl⟩
    obtain ⟨b,hb,l,r⟩ := directed_second hj jp jq
    obtain ⟨t,kt,rfl⟩ := legal_to A B U H hg u hb.choose
    obtain ⟨a,ka,s,x⟩ := combine A hg kp kq
    obtain ⟨d,kd,g,y⟩ := combine A hg ka kt
    let v : R := ⟨d,t.b,fun _ h => stronger y (t.ok _ h)⟩
    have hv : v ∈ S.pool := kd.choose
    have hp : p ∈ S.pool := kp.choose
    have hq : q ∈ S.pool := kq.choose
    exact ⟨⟨_,in_carrier number hv⟩,⟨v,kd,hb,rfl⟩,
      (order_iff number hv hp).mpr ⟨fun _ _ e => g _ _ (s _ _ e),l.change (u.agree (p := p) kp)⟩,
      (order_iff number hv hq).mpr ⟨fun _ _ e => g _ _ (x _ _ e),r.change (u.agree (p := q) kq)⟩⟩
  · rintro ⟨_,_⟩ ⟨_,m⟩ ⟨p,kp,jp,rfl⟩ l
    obtain ⟨q,rfl⟩ := mem_range.mp m
    have hp : p ∈ S.pool := kp.choose
    have d := (order_iff number hp q.property).mp l
    have kq : Carries P K q.val.a := ⟨q.property,hg.upward kp.choose_spec
      ((A.order _ _).mpr (graph_ext.mpr d.1))⟩
    have b := legal_of B hg u (p := q.val) kq
    have a := legal_of B hg u (p := p) kp
    exact ⟨q.val,kq,⟨b,hj.upward jp.choose_spec
      ((compare_iff a b).mpr (d.2.change (fun x h => (u.agree (p := q.val) kq x h).symm)))⟩,rfl⟩
  · intro D hd sub dense
    obtain ⟨T,m,s,w,l⟩ := section_dense H sep hg u hd sub dense
    have d (p : (quotient (extension_transitive P K) c o).Conditions) :
        ∃ q : (quotient (extension_transitive P K) c o).Conditions,
          (quotient (extension_transitive P K) c o).le q p ∧ q.val ∈ T := by
      obtain ⟨_,e⟩ := p
      obtain ⟨b,rfl⟩ := mem_range.mp e
      obtain ⟨q,hq,y,z⟩ := l b.val b.property
      exact ⟨⟨_,second_iff.mpr hq⟩,(compare_iff hq b.property).mpr y,z⟩
    obtain ⟨⟨_,h⟩,j,k⟩ := hj.meets m s d
    obtain ⟨b,rfl⟩ := mem_range.mp h
    obtain ⟨a,ka,v⟩ := (w _).mp k
    obtain ⟨p,e⟩ := mem_range.mp (sub v)
    obtain ⟨f,g⟩ := pair_inj.mp e
    have kp := carries_eq (a := p.val.a) ka f
    have jp : p.val.b ∈ decoded J := by
      rw [show p.val.b = b.val from snd_inj g]
      exact ⟨b.property,j⟩
    exact ⟨⟨_,sub v⟩,⟨p.val,kp,jp,e⟩,v⟩

end IU13B.Factor
