import ArithmeticTransport1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

variable {K : ZFSet.{u}}

def triples (K : ZFSet.{u}) := prod K (prod K K)
def quads (K : ZFSet.{u}) := prod K (triples K)
def quad (a b c d : ZFSet.{u}) := pair a (tuple b c d)
def omitArg (i : Fin 4) (a b c d : ZFSet.{u}) :=
  match i with
  | 0 => tuple b c d
  | 1 => tuple a c d
  | 2 => tuple a b d
  | 3 => tuple a b c

def Face (K : ZFSet.{u}) (i : Fin 4) (x y : ZFSet.{u}) :=
  ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ∃ d ∈ K, x = quad a b c d ∧ y = omitArg i a b c d

def faceGraph (K : ZFSet.{u}) (i : Fin 4) := relation (quads K) (triples K) (Face K i)

variable {A : Type (u+1)} {e : Env M A} (U : Space M) {a b c d x y k : A → ZFSet.{u}}

def omitTest (i : Fin 4) (ha : Slot e a) (hb : Slot e b) (hc : Slot e c)
    (hd : Slot e d) (hy : Slot e y) :
    Test e (fun w => y w = omitArg i (a w) (b w) (c w) (d w)) := by
  match i with
  | 0 => exact tupleIs U hb hc hd hy
  | 1 => exact tupleIs U ha hc hd hy
  | 2 => exact tupleIs U ha hb hd hy
  | 3 => exact tupleIs U ha hb hc hy

def quadTestIs (ha : Slot e a) (hb : Slot e b) (hc : Slot e c) (hd : Slot e d) (hx : Slot e x) :
    Test e (fun w => x w = quad (a w) (b w) (c w) (d w)) := by
  apply (Test.ex ((tupleIs U hb.up hc.up hd.up Slot.new).and
    (Test.pairIs U ha.up Slot.new hx.up))).iff_of
  intro w hw
  constructor
  · rintro ⟨d,_,hd,h⟩
    dsimp only at hd h
    rwa [hd] at h
  exact fun t => ⟨_,U.pairing (hb.inside hw) (U.pairing (hc.inside hw) (hd.inside hw)),rfl,t⟩

def faceTest (i : Fin 4) (hk : Slot e k) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => Face (k w) i (x w) (y w)) :=
  Test.someIn U hk (Test.someIn U hk.up (Test.someIn U hk.up.up (Test.someIn U hk.up.up.up
    ((quadTestIs U Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new hx.up.up.up.up).and
      (omitTest U i Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new hy.up.up.up.up)))))

theorem face_entry (i : Fin 4) {a b c d : ZFSet.{u}}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    pair (quad a b c d) (omitArg i a b c d) ∈ faceGraph K i := by
  refine rel_mem.mpr ⟨pair_mem_prod.mpr ⟨ha,pair_mem_prod.mpr ⟨hb,pair_mem_prod.mpr ⟨hc,hd⟩⟩⟩,
    ?_,a,ha,b,hb,c,hc,d,hd,rfl,rfl⟩
  have q {r s t : ZFSet.{u}} (hr : r ∈ K) (hs : s ∈ K) (ht : t ∈ K) :
      tuple r s t ∈ triples K := pair_mem_prod.mpr ⟨hr,pair_mem_prod.mpr ⟨hs,ht⟩⟩
  match i with
  | 0 => exact q hb hc hd
  | 1 => exact q ha hc hd
  | 2 => exact q ha hb hd
  | 3 => exact q ha hb hc

include U in
theorem four_coordinates (hk : K ∈ M) (i : Fin 4) :
    faceGraph K i ∈ M ∧ IsFunc (quads K) (triples K) (faceGraph K i) := by
  have v := U.prod hk (U.prod hk hk)
  have w := U.prod hk v
  have s := two hk hk
  have t := (s.cons v).cons w
  refine ⟨relation_mem U w v s (faceTest U i (parameter t 2).up.up Slot.new.up Slot.new),
    fun _ h => by unfold faceGraph relation at h; exact (mem_sep.mp h).1,?_⟩
  intro x hx
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_prod.mp hx
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_prod.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod.mp hz
  refine ⟨_,face_entry i ha hb hc hd,fun y h => ?_⟩
  obtain ⟨_,_,a',_,b',_,c',_,d',_,eq,l⟩ := rel_mem.mp h
  have eq1 := pair_inj.mp eq
  have eq2 := pair_inj.mp eq1.2
  have eq3 := pair_inj.mp eq2.2
  rw [eq1.1,eq2.1,eq3.1,eq3.2]
  exact l


end IU1634.Internal
