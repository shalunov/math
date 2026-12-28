import NetSchedule1634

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
  {A T σ a b c t V : ZFSet.{u}}

include B in
theorem select_nets (P Q : InternalForcing M) (p : P.Conditions) (ht : T ∈ M)
    (f : Pow M Q.carrier V) (r : Ranked M Q.carrier)
    (all : ∀ j ∈ grid, ∃ S ∈ V, Criterion P Q T p.val j S) :
    ∃ F ∈ M, IsFunc grid V F ∧ ∀ n k S, pair (pair n k) S ∈ F → NetCode P Q T n k p.val S := by
  have o := P.order_mem
  have i := Q.order_mem
  have w := B.nat
  have a := P.down P.carrier_mem p.property
  have b := Q.carrier_mem
  have gm := B.space.prod w w
  have d : relation grid V (Criterion P Q T p.val) ∈ M := by
    apply B.rel gm f.1
    unfold Criterion NetCode Width Coding RecordsBit CompatibleAt
    internal_def
  obtain ⟨F,hF,m,s⟩ := Ranked.pick B (Ranked.power B r f) gm d (by
    intro j hj
    obtain ⟨S,k,y⟩ := all j hj
    exact ⟨_,k,rel_mem.mpr ⟨hj,k,y⟩⟩)
  refine ⟨F,hF,m,fun n k S z => ?_⟩
  obtain ⟨_,_,_,_,_,_,e,x⟩ := rel_mem.mp (s z)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact x

def Thin (J : IsProduct P Q R) (T : ZFSet.{u}) (p : P.Conditions) (E : ZFSet.{u}) :=
  ∀ n ∈ omega, ∀ k ∈ omega, ∀ u : P.Conditions, P.le u p → ∀ q : Q.Conditions,
    Width M q.val k → pair n (J.pack u q).val ∈ T →
    ∃ r : Q.Conditions, r.val ∈ E ∧ pair n (J.pack p r).val ∈ T ∧ MeetsRight Q q r

include B J in
theorem countable_net (v : Levels M l a b c t) (h : Entries R omega σ T)
    (u : IsCohen M t a P) (w : IsCohen M A omega Q)
    (r : Ranked M Q.carrier) (d : Ranked M (prod Q.carrier omega))
    {G : Set R.Conditions} (g : Generic R G) :
    ∃ p ∈ J.left G, ∃ E ∈ M, E ⊆ Q.carrier ∧ Below M E omega ∧ Thin J T p E := by
  obtain ⟨V,f⟩ := B.space.power r.1
  obtain ⟨p,hp,all⟩ := net_schedule B J v h u w f g
  obtain ⟨F,hF,m,z⟩ := select_nets B P Q p h.mem f r all
  let L := relation grid Q.carrier (fun j q => ∃ S ∈ M, pair j S ∈ F ∧ q ∈ S)
  have gm := B.space.prod B.nat B.nat
  have lm : L ∈ M := B.rel gm r.1 (by internal_def)
  let E := ZFSet.sep (fun q => ∃ j ∈ M, pair j q ∈ L) Q.carrier
  have em : E ∈ M := B.sep r.1 (by internal_def)
  have sub : E ⊆ Q.carrier := fun _ x => (mem_sep.mp x).1
  refine ⟨p,hp,E,em,sub,B.countable_union r.1 gm lm d B.grid_small ?_ em sub ?_,?_⟩
  · intro j hj
    obtain ⟨n,hn,k,hk,rfl⟩ := mem_prod.mp hj
    obtain ⟨S,l,_⟩ := m.2 _ hj
    obtain ⟨a,b⟩ := (f.2 S).mp (pair_mem_prod.mp (m.1 l)).2
    refine ⟨S,a,b,B.decode_width a B.nat B.natInfinite.1.1 (z _ _ _ l).1,?_⟩
    intro q _ y
    obtain ⟨_,_,S',_,l',s⟩ := rel_mem.mp y
    exact func_single m l' l ▸ s
  · intro q e
    obtain ⟨_,j,_,a⟩ := mem_sep.mp e
    exact ⟨j,(rel_mem.mp a).1,a⟩
  intro n hn k hk t a q y l
  have j : pair n k ∈ grid := pair_mem_prod.mpr ⟨hn,hk⟩
  obtain ⟨S,i,_⟩ := m.2 _ j
  obtain ⟨sm,sb⟩ := (f.2 _).mp (pair_mem_prod.mp (m.1 i)).2
  obtain ⟨_,b,c⟩ := z _ _ _ i
  obtain ⟨x,xm,xs,e,_,ec,b₁,b₂⟩ := c _ (P.down P.carrier_mem t.property) a
    _ (Q.down Q.carrier_mem q.property) q.property y ((records_iff J t q).mpr l)
  exact ⟨⟨_,sb xs⟩,mem_sep.mpr ⟨sb xs,_,B.transitive gm j,
    rel_mem.mpr ⟨j,sb xs,_,sm,i,xs⟩⟩,(records_iff J p ⟨x,sb xs⟩).mp (b _ xm xs),
    ⟨_,ec⟩,b₁,b₂⟩

end IU1634.Internal
