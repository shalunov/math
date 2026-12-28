import FaceTags1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {K E F C P A T : ZFSet.{u}}

def Side (M F C P A e x z : ZFSet.{u}) :=
  ∃ r ∈ M, ∃ s ∈ M, pair e r ∈ P ∧ TaggedBy M F C r s x ∧
    ∀ n ∈ M, pair e n ∈ A → pair n z ∈ s

def Proposal (M E F C : ZFSet.{u}) (P A : Fin 4 → ZFSet.{u}) (t z : ZFSet.{u}) :=
  ∃ e ∈ E, ∃ x ∈ M, ∃ y ∈ M, ∃ v ∈ M, ∃ w ∈ M, t = quad x y v w ∧
    Side M F C (P 0) (A 0) e x z ∧ Side M F C (P 1) (A 1) e y z ∧
    Side M F C (P 2) (A 2) e v z ∧ Side M F C (P 3) (A 3) e w z

variable {V : Type (u+1)} {d : Env M V} {f c p a e x z : V → ZFSet.{u}}

def sideTest (hf : Slot d f) (hc : Slot d c) (hp : Slot d p) (ha : Slot d a)
    (he : Slot d e) (hx : Slot d x) (hz : Slot d z) :
    Test d (fun v => Side M (f v) (c v) (p v) (a v) (e v) (x v) (z v)) :=
  Test.ex (Test.ex ((Test.edge U he.up.up Slot.new.up hp.up.up).and
    ((taggedTest U hf.up.up hc.up.up Slot.new.up Slot.new hx.up.up).and
      (Test.all ((Test.edge U he.up.up.up Slot.new ha.up.up.up).imp
        (Test.edge U Slot.new hz.up.up.up Slot.new.up))))))

include U in
theorem proposal_in (he : E ∈ M) (hk : K ∈ M) (hf : F ∈ M) (hc : C ∈ M)
    {P A : Fin 4 → ZFSet.{u}} (hp : ∀ i, P i ∈ M) (ha : ∀ i, A i ∈ M) :
    relation E K (Proposal M E F C P A) ∈ M := by
  have u := ((((((((two (hp 3) (ha 3)).cons (ha 2)).cons (hp 2)).cons
    (ha 1)).cons (hp 1)).cons (ha 0)).cons (hp 0)).cons hc).cons hf
  have v := (u.cons hk).cons he
  let f := (parameter v 2).up.up.up.up.up.up.up
  let c := (parameter v 3).up.up.up.up.up.up.up
  exact relation_mem U he hk u
    (Test.someIn U (parameter v 0).up.up (Test.ex (Test.ex (Test.ex (Test.ex
      ((quadTestIs U Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new
        Slot.new.up.up.up.up.up.up).and
       ((sideTest U f c (parameter v 4).up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up
         Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up.up.up.up).and
        ((sideTest U f c (parameter v 6).up.up.up.up.up.up.up (parameter v 7).up.up.up.up.up.up.up
          Slot.new.up.up.up.up Slot.new.up.up Slot.new.up.up.up.up.up).and
         ((sideTest U f c (parameter v 8).up.up.up.up.up.up.up (parameter v 9).up.up.up.up.up.up.up
           Slot.new.up.up.up.up Slot.new.up Slot.new.up.up.up.up.up).and
          (sideTest U f c (parameter v 10).up.up.up.up.up.up.up (parameter v 11).up.up.up.up.up.up.up
           Slot.new.up.up.up.up Slot.new Slot.new.up.up.up.up.up))))))))))

def DefaultLeast (E K T : ZFSet.{u}) :=
  relation E K (fun x z => (pair x z ∈ T ∧ ¬ ∃ y ∈ z, pair x y ∈ T) ∨
    (z = ∅ ∧ ¬ ∃ y ∈ K, pair x y ∈ T))

include U in
theorem least_in (he : E ∈ M) (hk : K ∈ M) (hz : ∅ ∈ K) (ht : T ∈ M) :
    DefaultLeast E K T ∈ M := by
  have r := two ht (U.down hk hz)
  have v := (r.cons hk).cons he
  exact relation_mem U he hk r
    (((Test.edge U Slot.new.up Slot.new (parameter v 2).up.up).and
      (Test.someIn U Slot.new (Test.edge U Slot.new.up.up Slot.new (parameter v 2).up.up.up)).not).or
      ((Test.eq Slot.new (parameter v 3).up.up).and
       (Test.someIn U (parameter v 1).up.up
         (Test.edge U Slot.new.up.up Slot.new (parameter v 2).up.up.up)).not))

theorem least_func (E T : ZFSet.{u}) (o : OrdinalSet K) (z : ∅ ∈ K) :
    IsFunc E K (DefaultLeast E K T) := by
  unfold DefaultLeast
  refine ⟨fun _ h => (mem_sep.mp h).1,fun x a => ?_⟩
  by_cases t : ∃ y ∈ K, pair x y ∈ T
  · obtain ⟨i,⟨b,l,k⟩,u⟩ := o.least t
    refine ⟨i,rel_mem.mpr ⟨a,b,.inl ⟨l,fun ⟨j,m,g⟩ => k _ m g⟩⟩,?_⟩
    intro j p
    obtain ⟨_,r,d⟩ := rel_mem.mp p
    obtain ⟨e,g⟩ := d.resolve_right (fun n => n.2 t)
    exact u j ⟨r,e,fun _ l v => g ⟨_,l,v⟩⟩
  refine ⟨∅,rel_mem.mpr ⟨a,z,.inr ⟨rfl,t⟩⟩,fun i p => ?_⟩
  obtain ⟨_,r,d⟩ := rel_mem.mp p
  exact (d.resolve_left (fun n => t ⟨_,r,n.1⟩)).1

end IU1634.Internal
