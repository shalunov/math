import FlagTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t w p A R D S i x y : ZFSet.{u}} (P : Plain M a b c)

def Raw (p A R D S : ZFSet.{u}) := pair p (pair (pair A R) (pair D S))

structure Form (P : Plain M a b c) (p A R D S : ZFSet.{u}) : Prop where
  add : p ∈ P.add.carrier
  outer : A ∈ M
  top : R ∈ M
  inner : D ∈ M
  thin : S ∈ M
  first : Tier M c b b A R
  second : Tier M c b a D S
  agrees : S ⊆ R

theorem raw_inj {p' A' R' D' S'}
    (e : Raw p A R D S = Raw p' A' R' D' S') :
    p = p' ∧ A = A' ∧ R = R' ∧ D = D' ∧ S = S' := by
  simp only [Raw,pair_inj] at e
  exact ⟨e.1,e.2.1.1,e.2.1.2,e.2.2⟩

theorem to_form (m : w ∈ P.full.carrier) : ∃ p A R D S, w = Raw p A R D S ∧ Form P p A R D S := by
  rw [P.last.carrier] at m
  obtain ⟨p,e,_,k,rfl⟩ := mem_prod.mp m
  obtain ⟨_,_,rfl,⟨A,am,R,rm,rfl,u⟩,⟨D,dm,S,sm,rfl,v⟩,_,_,_,_,⟨_,_,x⟩,⟨_,_,y⟩,z⟩ :=
    (P.q.cond _).mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp x
  obtain ⟨rfl,rfl⟩ := pair_inj.mp y
  exact ⟨_,_,_,_,_,rfl,e,am,rm,dm,sm,u,v,z⟩

variable {P} (h : Form P p A R D S)

include h in
theorem Form.mem : Raw p A R D S ∈ P.full.carrier := by
  rw [P.last.carrier]
  exact pair_mem_prod.mpr ⟨h.add,(P.q.cond _).mpr ⟨_,_,rfl,⟨_,h.outer,_,h.top,rfl,h.first⟩,
    ⟨_,h.inner,_,h.thin,rfl,h.second⟩,_,h.top,_,h.thin,⟨_,h.outer,rfl⟩,⟨_,h.inner,rfl⟩,h.agrees⟩⟩

include B h in
theorem Form.lead : Leads M (Raw p A R D S) p :=
  ⟨_,B.space.pairing (B.space.pairing h.outer h.top) (B.space.pairing h.inner h.thin),rfl⟩

def Pieces (M w A R D S : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ q ∈ M, ∃ u ∈ M, ∃ v ∈ M,
    w = pair p q ∧ q = pair u v ∧ u = pair A R ∧ v = pair D S

include B h in
theorem Form.pieces : Pieces M (Raw p A R D S) A R D S :=
  ⟨_,P.add.down P.add.carrier_mem h.add,_,B.space.pairing (B.space.pairing h.outer h.top) (B.space.pairing h.inner h.thin),
    _,B.space.pairing h.outer h.top,_,B.space.pairing h.inner h.thin,rfl,
    rfl,rfl,rfl⟩

theorem pieces_of_raw {E T C U} (k : Pieces M (Raw p A R D S) E T C U) :
    A = E ∧ R = T ∧ D = C ∧ S = U := by
  obtain ⟨_,_,_,_,_,_,_,_,e,rfl,rfl,rfl⟩ := k
  exact (raw_inj e).2

def Normal (M w : ZFSet.{u}) := ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M,
  Pieces M w A R D S ∧ ∀ i ∈ M, i ∈ D → i ∈ A

include B h in
theorem Form.normal : Normal M (Raw p A R D S) ↔ D ⊆ A := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,k,t⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw k
    exact fun _ u => t _ (B.transitive h.inner u) u
  exact fun t => ⟨_,h.outer,_,h.top,_,h.inner,_,h.thin,h.pieces B,fun _ _ e => t e⟩

end IU1634.Internal
