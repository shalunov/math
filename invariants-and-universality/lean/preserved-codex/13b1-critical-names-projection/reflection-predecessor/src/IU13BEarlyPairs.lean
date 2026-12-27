import IU13BEarlySlots

/-! A pair of arbitrary names over the same preorder, built uniformly
without a greatest condition. The defining formula works in Replacement. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal ZFSet
variable {s : Ground} {M : Z} {P : InternalForcing M} {u v z : Z}

def two (P : InternalForcing M) (u v : Z) := prod {u,v} P.carrier

def ordered (P : InternalForcing M) (u v : Z) :=
  two P (two P u u) (two P u v)

theorem two_mem (s : Ground) (hu : u ∈ s.M) (hv : v ∈ s.M) : two s.P u v ∈ s.M :=
  have b := s.B.checkFragment s.P
  b.prod (b.upair hu hv) s.P.carrier_mem

theorem ordered_mem (s : Ground) (hu : u ∈ s.M) (hv : v ∈ s.M) :
    ordered s.P u v ∈ s.M :=
  two_mem s (two_mem s hu hu) (two_mem s hu hv)

theorem two_name (hu : HereditaryName P u) (hv : HereditaryName P v) :
    HereditaryName P (two P u v) := by
  apply (hereditaryName_iff P _).mpr
  intro e he
  obtain ⟨a,ha,p,hp,rfl⟩ := mem_prod.mp he
  refine ⟨_,⟨_,hp⟩,rfl,?_⟩
  rcases mem_pair.mp ha with rfl|rfl
  · exact hu
  · exact hv

theorem ordered_name (hu : HereditaryName P u) (hv : HereditaryName P v) :
    HereditaryName P (ordered P u v) :=
  two_name (two_name hu hu) (two_name hu hv)

theorem two_val {G : Set P.Conditions} (hg : G.Nonempty) (u v : Z) :
    val P G (two P u v) = {val P G u, val P G v} := by
  apply ZFSet.ext
  intro z
  rw [mem_val,mem_pair]
  obtain ⟨p,hp⟩ := hg
  constructor
  · rintro ⟨t,q,m,_,rfl⟩
    exact (mem_pair.mp (pair_mem_prod.mp m).1).imp (congrArg _) (congrArg _)
  · rintro (rfl | rfl)
    · exact ⟨u,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),p.property⟩,hp,rfl⟩
    · exact ⟨v,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),p.property⟩,hp,rfl⟩

theorem ordered_val {G : Set P.Conditions} (hg : G.Nonempty) (u v : Z) :
    val P G (ordered P u v) = pair (val P G u) (val P G v) := by
  rw [ordered,two_val hg,two_val hg,two_val hg,pair_eq_singleton]
  rfl

def Two (M c u v z : Z) :=
  ∀ e ∈ M, e ∈ z ↔ ∃ p ∈ c, e = pair u p ∨ e = pair v p

def Ordered (M c u v z : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, Two M c u u a ∧ Two M c u v b ∧ Two M c a b z

theorem two_iff (s : Ground) (hu : u ∈ s.M) (hv : v ∈ s.M) (hz : z ∈ s.M) :
    Two s.M s.P.carrier u v z ↔ z = two s.P u v := by
  have eq (e : Z) : e ∈ two s.P u v ↔ ∃ p ∈ s.P.carrier, e = pair u p ∨ e = pair v p := by
    constructor
    · intro he
      obtain ⟨a,ha,p,hp,rfl⟩ := mem_prod.mp he
      exact ⟨_,hp,(mem_pair.mp ha).imp (congrArg (pair · p)) (congrArg (pair · p))⟩
    · rintro ⟨p,hp,rfl|rfl⟩
      · exact pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),hp⟩
      · exact pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),hp⟩
  constructor
  · intro h
    exact ZFSet.ext fun e =>
      ⟨fun m => (eq e).mpr ((h e (s.P.down hz m)).mp m),
       fun m => (h e (s.P.down (two_mem s hu hv) m)).mpr ((eq e).mp m)⟩
  · rintro rfl e _
    exact eq e

theorem ordered_iff (s : Ground) (hu : u ∈ s.M) (hv : v ∈ s.M) (hz : z ∈ s.M) :
    Ordered s.M s.P.carrier u v z ↔ z = ordered s.P u v := by
  constructor
  · rintro ⟨a,ma,b,mb,i,j,k⟩
    rw [(two_iff s ma mb hz).mp k,(two_iff s hu hu ma).mp i,(two_iff s hu hv mb).mp j]
    rfl
  · rintro rfl
    have a := two_mem s hu hu
    have b := two_mem s hu hv
    exact ⟨_,a,_,b,(two_iff s hu hu a).mpr rfl,(two_iff s hu hv b).mpr rfl,
       (two_iff s a b hz).mpr rfl⟩

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def two (c u v z : Tm) : Fm := allm fun e =>
  equiv (member e z) (Eb c fun p => either (equal e (op u p)) (equal e (op v p)))
def paired (c u v z : Tm) : Fm :=
  exm fun a => exm fun b => both (two c u u a) (both (two c u v b) (two c a b z))
end Form

end IU13B.Early
