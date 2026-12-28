import TraceDense1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r p b i j n m t c x L : ZFSet.{u}}

def EventAt (M t n m j : ZFSet.{u}) :=
  ∃ x ∈ M, x = pair m t ∧ pair n x ∈ j

def ExcludedAt (M t n x : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ d ∈ M, x = pair p d ∧ ∃ b ∈ M, ∃ e ∈ M, d = pair b e ∧
    ∃ i ∈ M, ∃ j ∈ M, e = pair i j ∧ ∃ m ∈ M, m ∈ omega ∧ EventAt M t n m j

def Posted (M L n m x : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ d ∈ M, x = pair p d ∧ ∃ b ∈ M, ∃ e ∈ M, d = pair b e ∧
    ∃ i ∈ M, ∃ j ∈ M, e = pair i j ∧ ∃ c ∈ M, pair b c ∈ L ∧ EventAt M c n m i

include B in
theorem blocked_mem (R : InternalForcing M) (tm : t ∈ M) (nm : n ∈ M) :
    ZFSet.sep (ExcludedAt M t n) R.carrier ∈ M := by
  have o := B.nat
  exact B.sep R.carrier_mem (by unfold ExcludedAt EventAt; internal_def)

include B in
theorem played_mem (vm : V ∈ M) (tm : t ∈ M) :
    relation (bitSets M V) (cyls M) (Plays M t) ∈ M := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  exact B.rel (bit_sets B.space B.nat vm B.bits)
    (fin_in B.space B.nat (B.space.prod B.bits (B.space.prod B.nat B.bits)))
    (by unfold Plays RecordedLit AtCoord; internal_def)

include B in
theorem posted_mem (R : InternalForcing M) (lm : L ∈ M) (nm : n ∈ M) (mm : m ∈ M) :
    ZFSet.sep (Posted M L n m) R.carrier ∈ M :=
  B.sep R.carrier_mem (by unfold Posted EventAt; internal_def)

variable (a : Entry P V f r x p b i j)
include a

include B in
theorem Entry.blocked (tm : t ∈ M) : ExcludedAt M t n x ↔ ∃ m ∈ omega, tuple n m t ∈ j := by
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,d,_,_,_,_,k,m,_,u,_,_,rfl,h⟩
    have eq := (pair_inj.mp (a.code.symm.trans e)).2.trans d
    exact ⟨_,u,(pair_inj.mp ((pair_inj.mp eq).2.trans k)).2.symm ▸ h⟩
  rintro ⟨m,u,h⟩
  have bm := (fin_mem.mp a.bits).2.1
  have im := (fin_mem.mp a.pos).2.1
  have jm := (fin_mem.mp a.neg).2.1
  have cm := B.space.pairing im jm
  have mm := B.transitive B.nat u
  exact ⟨_,B.transitive P.carrier_mem a.base,_,B.space.pairing bm cm,a.code,_,bm,_,cm,
    rfl,_,im,_,jm,rfl,_,mm,u,_,B.space.pairing mm tm,rfl,h⟩

include B in
theorem Entry.posted (mm : m ∈ M) :
    Posted M (relation (bitSets M V) (cyls M) (Plays M t)) n m x ↔
      ∃ c ∈ cyls M, tuple n m c ∈ i ∧ Plays M t b c := by
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,d,_,_,_,_,k,c,_,q,_,_,rfl,h⟩
    have eq := (pair_inj.mp (a.code.symm.trans e)).2.trans d
    obtain ⟨_,s,j⟩ := rel_mem.mp q
    exact ⟨_,s,(pair_inj.mp ((pair_inj.mp eq).2.trans k)).1.symm ▸ h,(pair_inj.mp eq).1.symm ▸ j⟩
  rintro ⟨c,v,l,h⟩
  have bm := (fin_mem.mp a.bits).2.1
  have im := (fin_mem.mp a.pos).2.1
  have jm := (fin_mem.mp a.neg).2.1
  have cm := B.space.pairing im jm
  have tm := (fin_mem.mp v).2.1
  exact ⟨_,B.transitive P.carrier_mem a.base,_,B.space.pairing bm cm,a.code,_,bm,_,cm,
    rfl,_,im,_,jm,rfl,_,tm,rel_mem.mpr ⟨a.bits,v,h⟩,_,B.space.pairing mm tm,rfl,l⟩

end IU1634.Internal
