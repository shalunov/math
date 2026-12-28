import NetCode1634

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
  {A T σ a b c t V n k : ZFSet.{u}}

def Criterion (P Q : InternalForcing M) (T p j S : ZFSet.{u}) :=
  ∃ n ∈ M, ∃ k ∈ M, j = pair n k ∧ NetCode P Q T n k p S

def SettlesBits (P Q : InternalForcing M) (T V : ZFSet.{u}) :=
  relation grid P.carrier (fun j p => ∃ S ∈ M, S ∈ V ∧ Criterion P Q T p j S)

include B in
theorem settles_mem (P Q : InternalForcing M) (ht : T ∈ M) (hv : V ∈ M) :
    SettlesBits P Q T V ∈ M := by
  have o := P.order_mem
  have i := Q.order_mem
  have r := Q.carrier_mem
  have w := B.nat
  apply B.rel (B.space.prod w w) P.carrier_mem
  unfold Criterion NetCode Width Coding RecordsBit CompatibleAt
  internal_def

include B in
theorem settles_iff (P Q : InternalForcing M) (p : P.Conditions) (f : Pow M Q.carrier V)
    (hn : n ∈ omega) (hk : k ∈ omega) :
    pair (pair n k) p.val ∈ SettlesBits P Q T V ↔ ∃ S ∈ V, NetCode P Q T n k p.val S := by
  constructor
  · intro e
    obtain ⟨_,_,S,_,m,_,_,_,_,w,y⟩ := rel_mem.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    exact ⟨_,m,y⟩
  rintro ⟨S,m,y⟩
  exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨hn,hk⟩,p.property,_,B.transitive f.1 m,m,
    _,B.transitive B.nat hn,_,B.transitive B.nat hk,rfl,y⟩

include B J in
theorem net_schedule (v : Levels M l a b c t) (h : Entries R omega σ T)
    (u : IsCohen M t a P) (w : IsCohen M A omega Q) (f : Pow M Q.carrier V)
    {G : Set R.Conditions} (g : Generic R G) :
    ∃ p ∈ J.left G, ∀ j ∈ grid, ∃ S ∈ V, Criterion P Q T p.val j S := by
  have gl := (J.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  obtain ⟨p,hp⟩ := gl.nonempty
  have d := settles_mem B P Q h.mem f.1
  have m := B.space.prod B.nat B.nat
  obtain ⟨p',hp',_,l⟩ := prep_meet B v u m B.grid_small d gl p hp (by
    intro j hj x _
    obtain ⟨n,hn,k,hk,rfl⟩ := mem_prod.mp hj
    obtain ⟨y,le,S,sm,sy,code⟩ := code_dense B J h w x n hk
    exact ⟨y,le,(settles_iff B P Q y f hn hk).mpr ⟨_,(f.2 _).mpr ⟨sm,sy⟩,code⟩⟩) (by
    intro j hj x y le xt
    obtain ⟨n,hn,k,hk,rfl⟩ := mem_prod.mp hj
    obtain ⟨S,ms,c⟩ := (settles_iff B P Q x f hn hk).mp xt
    exact (settles_iff B P Q y f hn hk).mpr
      ⟨_,ms,net_down J h le ((f.2 _).mp ms).2 c⟩)
  refine ⟨p',hp',fun j hj => ?_⟩
  obtain ⟨_,_,S,_,sm,r⟩ := rel_mem.mp (l j hj)
  exact ⟨_,sm,r⟩

end IU1634.Internal
