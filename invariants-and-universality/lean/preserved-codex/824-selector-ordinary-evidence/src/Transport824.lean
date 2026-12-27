import Realize824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Bad
open Indexed UnionCode Approx
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)

def up (i : O N) : O M := ⟨_,(j.nat_iff _).mpr i.property⟩
theorem onto (x : O M) : ∃ i : O N, up j i = x := by
  obtain ⟨a,na,e⟩ := j.nat_back x.property
  exact ⟨⟨a,na⟩,Subtype.ext e⟩
theorem same_number (a b : O N) : up j a = up j b ↔ a = b :=
  ⟨fun e => Subtype.ext (j.inj (congrArg Subtype.val e)),congrArg _⟩

theorem address (a b : O N) :
    pair j.outside (up j a) (up j b) = up j (pair j.inside a b) :=
  Subtype.ext (Address.index_unique j.outside (Indexed.index j.outside (up j a) (up j b))
    ((j.idx_iff ..).mpr (Indexed.index j.inside a b)))

theorem starts :
    zero j.outside = up j (zero j.inside) ∧ one j.outside = up j (one j.inside) ∧
      two j.outside = up j (two j.inside) :=
  ⟨Subtype.ext j.empty.symm,Subtype.ext j.one.symm,Subtype.ext j.two.symm⟩

theorem at_bit {r : N.obj} (rr : real N r) (a : O N) :
    onBit M (j.i r) (up j a) ↔ onBit N r a := by
  change M.app (j.i r) (j.i a.val) = M.one ↔ N.app r a.val = N.one
  rw [j.app rr a.property,← j.one,j.eq_iff]

theorem fixed_pin {r : N.obj} (rr : real N r) (d sign value : Bool) (i : O N) :
    forced j.outside (j.i r) d sign value (up j i) ↔ forced j.inside r d sign value i := by
  unfold forced
  obtain ⟨z,o,t⟩ := starts j
  rw [z,o,t,address,same_number]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨x,k,y⟩
    obtain ⟨a,rfl⟩ := onto j x
    rw [address,same_number] at k
    exact ⟨a,k,(at_bit j rr a).symm.trans y⟩
  · rintro ⟨x,k,y⟩
    refine ⟨up j x,?_,(at_bit j rr x).trans y⟩
    rw [address,same_number,k]

theorem linked (d : Bool) (i k : O N) :
    sync j.outside d (up j i) (up j k) ↔ sync j.inside d i k := by
  unfold sync
  obtain ⟨z,o,_⟩ := starts j
  rw [z,o]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨x,a,b⟩
    obtain ⟨l,rfl⟩ := onto j x
    rw [address,same_number] at a b
    exact ⟨l,a,b⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨up j x,(address ..).symm,(address ..).symm⟩

theorem raised {D : System N} {p r : N.obj} {d sign : Bool} (rp : real N p) (rr : real N r)
    (e : realizes j.inside D p r d sign) :
    realizes j.outside (lift j D) (j.i p) (j.i r) d sign := by
  refine ⟨j.records_up rp e.1,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := onto j x
    obtain ⟨a,b,rfl⟩ := decompose j.inside i
    refine (j.mem ..).trans ((e.2.1 _).trans ?_)
    rw [← address,gate_ok,gate_ok]
    change (¬ N.mem a.val N.two) ↔ ¬ M.mem (j.i a.val) M.two
    rw [← j.two,j.mem]
  · intro x y
    obtain ⟨i,rfl⟩ := onto j x
    obtain ⟨k,rfl⟩ := onto j y
    exact (j.at_pair D.equal i.val k.val).trans ((e.2.2.1 _ _).trans (linked j ..).symm)
  · intro x
    obtain ⟨i,rfl⟩ := onto j x
    exact (j.mem i.val D.yes).trans ((e.2.2.2.1 _).trans (fixed_pin j rr ..).symm)
  · intro x
    obtain ⟨i,rfl⟩ := onto j x
    exact (j.mem i.val D.no).trans ((e.2.2.2.2 _).trans (fixed_pin j rr ..).symm)
end Brief824.Bad
