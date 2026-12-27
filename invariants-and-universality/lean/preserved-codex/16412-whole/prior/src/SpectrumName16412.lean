import SpectrumMap16412
import UniformNames16412

/-! One ordinary ground subset name for the full graph of u. The domain,
ordinal values and product labels are constructed before coding the graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable (E : CohenExtension.{u})

theorem ground_product {A B C : E.ground.obj} (h : E.ground.Product A B C) :
    E.extension.Product (E.includeGround A) (E.includeGround B) (E.includeGround C) := by
  intro z
  rw [E.membership]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := (h t).mp ht
    exact ⟨_,_,(E.toGenericPair.lift_mem _ _).mpr hx,(E.toGenericPair.lift_mem _ _).mpr hy,
      E.toGenericPair.lift_ordered x y⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (E.membership _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp hy
    exact ⟨_,(h _).mpr ⟨_,_,ha,hb,rfl⟩,E.toGenericPair.lift_ordered a b⟩

def NamedSubset (A : E.ground.obj) (y : E.extension.obj) : Prop :=
  E.extension.sub y (E.includeGround A) ∧
  ∃ P C a, (∀ p, E.ground.mem p P ↔ E.ground.AddCondition p) ∧ E.ground.Product A P C ∧
    E.ground.mem a (E.ground.power C) ∧
    ∀ x, E.extension.mem (E.includeGround x) y ↔
      ∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
        E.ground.atPair a x p

theorem name_subset {A : E.ground.obj} {y : E.extension.obj}
    (hy : E.extension.sub y (E.includeGround A)) : NamedSubset E A y := by
  obtain ⟨P,hp,_⟩ := E.size
  obtain ⟨C,hc⟩ := E.ground.cartesian A P
  obtain ⟨a,h,read⟩ := ordinarySubsetNames_of_model E _ _ hy
  refine ⟨hy,P,C,a,hp,hc,(E.ground.laws.power_spec _ _).mpr ?_,?_⟩
  · intro t ht
    obtain ⟨x,p,hx,m,e⟩ := h _ ht
    exact (hc _).mpr ⟨x,p,hx,(hp _).mpr m,e⟩
  · intro x
    constructor
    · intro m
      exact (read x ((E.toGenericPair.lift_mem _ _).mp (hy _ m))).mp m
    · rintro ⟨p,u,v,w⟩
      obtain ⟨i,j,hi,_,e⟩ := h _ w
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E.ground) e
      exact (read x hi).mpr ⟨p,u,v,w⟩

def NamedSchedule (b f : E.extension.obj) : Prop :=
  ∃ k X Y, E.ground.Next E.ground.K k ∧ E.includeGround k = b ∧
    E.ground.Product (E.ground.succ E.ground.K) E.ground.omega X ∧
    E.ground.Product X (E.ground.succ k) Y ∧ NamedSubset E Y f

theorem name_schedule {b D f : E.extension.obj} (hb : E.extension.Next E.extension.K b)
    (h : SpectrumMap E.extension b D f) : NamedSchedule E b f := by
  let V := E.ground
  let N := E.extension
  obtain ⟨k,hk,_⟩ := E.gch _ V.laws.K_spec.1
  have eq := next_unique (M := N) (next_lift E hk) hb
  obtain ⟨X,hX⟩ := V.cartesian (V.succ V.K) V.omega
  obtain ⟨Y,hY⟩ := V.cartesian X (V.succ k)
  refine ⟨k,X,Y,hk,eq,hX,hY,name_subset E ?_⟩
  have ix := ground_product E hX
  have iy := ground_product E hY
  have pr := E.preserve E.ccc
  change E.ground.Product _ _ _ at hX
  change E.extension.Product (E.includeGround (E.ground.succ E.ground.K))
    (E.includeGround E.ground.omega) _ at ix
  rw [E.toGenericPair.lift_succ,pr.K,pr.omega] at ix
  rw [E.toGenericPair.lift_succ,eq] at iy
  intro t ht
  obtain ⟨a,ha,e⟩ := h.graph.1 _ ht
  refine (iy _).mpr ⟨a,_,?_,(h.graph.2 _ ha).1,e⟩
  obtain ⟨l,p,rfl,u⟩ := (h.domain _).mp ha
  refine (ix _).mpr ⟨l,p,(N.mem_succ _ _).mpr ?_,u.nat,rfl⟩
  rcases compare_ord (M := N) u.1.1.1 N.laws.K_spec.1.1.1 with m|m|m
  · exact .inr m
  · exact .inl m
  · exact (not_self N _ (u.2.1 _ m)).elim

def LargeNames (l b : E.extension.obj) : Prop :=
  ∃ A P C, E.includeGround A = l ∧ E.ground.Card A ∧
    (∀ p, E.ground.mem p P ↔ E.ground.AddCondition p) ∧ E.ground.Product A P C ∧
    E.extension.Equinum (E.includeGround (E.ground.power C)) b ∧
    ∃ r s, NameSection E.extension l (E.includeGround (E.ground.power C)) E.generic r s

end IU16410.Spectrum
