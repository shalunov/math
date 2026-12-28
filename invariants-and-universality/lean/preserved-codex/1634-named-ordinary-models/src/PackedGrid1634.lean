import GuestLift1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V J E : ZFSet.{u}}

def Requests (V : ZFSet.{u}) := prod omega (prod V V)
def PlaceAt (n x y : ZFSet.{u}) := tuple n x y

def GridIndex (V J E : ZFSet.{u}) :=
  Injects (prod V grid) V J ∧ Injects (prod (Requests V) omega) (prod V V) E ∧
    ∀ n ∈ omega, ∀ x ∈ V, ∀ y ∈ V, ∀ k ∈ omega, ∀ u,
      pair (pair x (pair n k)) u ∈ J → pair (pair (PlaceAt n x y) k) (pair u y) ∈ E

def PackedPosition (M J p q : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, ∃ n ∈ M, ∃ k ∈ M, ∃ u ∈ M, q = pair u y ∧
    ∃ a ∈ M, a = pair n k ∧ ∃ b ∈ M, b = pair x a ∧ pair b u ∈ J ∧
      ∃ t ∈ M, t = pair x y ∧ ∃ s ∈ M, s = pair n t ∧ p = pair s k

theorem packed_iff {p q} (s : p ∈ prod (Requests V) omega) (h : V ∈ M)
    (j : Injects (prod V grid) V J) (B : Ground M l) :
    PackedPosition M J p q ↔ ∃ n ∈ omega, ∃ x ∈ V, ∃ y ∈ V, ∃ k ∈ omega,
      ∃ u, p = pair (PlaceAt n x y) k ∧ q = pair u y ∧ pair (pair x (pair n k)) u ∈ J := by
  constructor
  · rintro ⟨x,_,y,_,n,_,k,_,u,_,rfl,_,_,rfl,_,_,rfl,b,_,_,rfl,_,_,rfl,rfl⟩
    obtain ⟨d,e⟩ := pair_mem_prod.mp s
    obtain ⟨l,o⟩ := pair_mem_prod.mp d
    obtain ⟨v,w⟩ := pair_mem_prod.mp o
    exact ⟨_,l,_,v,_,w,_,e,_,rfl,rfl,b⟩
  rintro ⟨n,m,x,a,y,b,k,d,u,rfl,rfl,r⟩
  have nm := B.transitive B.nat m
  have km := B.transitive B.nat d
  have xm := B.transitive h a
  have ym := B.transitive h b
  have z := B.space.pairing nm km
  have v := B.space.pairing xm ym
  exact ⟨_,xm,_,ym,_,nm,_,km,_,B.transitive h (pair_mem_prod.mp (j.1.1 r)).2,
    rfl,_,z,rfl,_,B.space.pairing xm z,rfl,r,_,v,rfl,_,B.space.pairing nm v,rfl,rfl⟩

include B in
theorem request_bound (v : Square M V) : AtMost M V (Requests V) :=
  AtMost.times B ⟨B.nat,v.omega_le B⟩ ((v.self B).times B (v.self B) v) v

include B in
theorem grid_index (v : Square M V) : ∃ J ∈ M, ∃ E ∈ M, GridIndex V J E := by
  have a : AtMost M V omega := ⟨B.nat,v.omega_le B⟩
  obtain ⟨J,jm,j⟩ := ((v.self B).times B (a.times B a v) v).2
  let E := relation (prod (Requests V) omega) (prod V V) (PackedPosition M J)
  have em : E ∈ M := B.rel (B.space.prod (request_bound B v).1 B.nat)
    (B.space.prod v.mem v.mem) (by unfold PackedPosition; internal_def; exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  have atp {n x y k u} (l : n ∈ omega) (h : x ∈ V) (s : y ∈ V) (r : k ∈ omega)
      (e : pair (pair x (pair n k)) u ∈ J) :
      pair (pair (PlaceAt n x y) k) (pair u y) ∈ E := by
    have b : pair (PlaceAt n x y) k ∈ prod (Requests V) omega :=
      pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨h,s⟩⟩,r⟩
    exact rel_mem.mpr ⟨b,pair_mem_prod.mpr ⟨(pair_mem_prod.mp (j.1.1 e)).2,s⟩,
      (packed_iff b v.mem j B).mpr ⟨_,l,_,h,_,s,_,r,_,rfl,rfl,e⟩⟩
  refine ⟨_,jm,_,em,j,⟨⟨fun _ m => (mem_sep.mp m).1,?_⟩,?_⟩,fun _ l _ h _ s _ r _ => atp l h s r⟩
  · intro z m
    obtain ⟨_,d,k,r,rfl⟩ := mem_prod.mp m
    obtain ⟨n,l,_,e,rfl⟩ := mem_prod.mp d
    obtain ⟨x,h,y,s,rfl⟩ := mem_prod.mp e
    obtain ⟨u,t,_⟩ := j.1.2 _ (pair_mem_prod.mpr ⟨h,pair_mem_prod.mpr ⟨l,r⟩⟩)
    refine ⟨_,atp l h s r t,?_⟩
    intro u' q
    obtain ⟨_,_,_,_,_,_,_,_,_,w,rfl,t'⟩ := (packed_iff m v.mem j B).mp (rel_mem.mp q).2.2
    obtain ⟨g,rfl⟩ := pair_inj.mp w
    obtain ⟨rfl,rfl,rfl⟩ := tuple_eq g
    exact pair_inj.mpr ⟨func_single j.1 t' t,rfl⟩
  intro x y z m n
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,t⟩ :=
    (packed_iff (rel_mem.mp m).1 v.mem j B).mp (rel_mem.mp m).2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,w,t'⟩ :=
    (packed_iff (rel_mem.mp n).1 v.mem j B).mp (rel_mem.mp n).2.2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp w
  obtain ⟨rfl,rfl,rfl⟩ := tuple_eq (j.2 _ _ _ t t')
  rfl

end IU1634.Internal
