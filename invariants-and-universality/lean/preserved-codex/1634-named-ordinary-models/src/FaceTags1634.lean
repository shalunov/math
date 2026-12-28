import FaceProfile1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {K S T F C P A H E : ZFSet.{u}}

structure Tags (M T S K F C : ZFSet.{u}) : Prop where
  domain : T ∈ M
  codomain : K ∈ M
  first : F ∈ M
  second : C ∈ M
  seq : Sequences M omega K S
  index : Injects S K F
  code : Injects (prod T K) K C

def TaggedBy (M F C r s z : ZFSet.{u}) :=
  ∃ j ∈ M, pair s j ∈ F ∧ pair (pair r j) z ∈ C

variable {V : Type (u+1)} {e : Env M V} {f c r s z : V → ZFSet.{u}}

def taggedTest (hf : Slot e f) (hc : Slot e c) (hr : Slot e r) (hs : Slot e s) (hz : Slot e z) :
    Test e (fun w => TaggedBy M (f w) (c w) (r w) (s w) (z w)) :=
  Test.ex ((Test.edge U hs.up Slot.new hf.up).and
    (markTest U hr.up Slot.new hz.up hc.up))

variable (d : Tags M T S K F C)
include d
theorem Tags.separate {r s z u v} (i : TaggedBy M F C r s z) (j : TaggedBy M F C u v z) :
    r = u ∧ s = v := by
  obtain ⟨_,_,a,b⟩ := i
  obtain ⟨_,_,c,t⟩ := j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (d.code.2 _ _ _ b t)
  exact ⟨rfl,d.index.2 _ _ _ a c⟩

theorem Tags.single {r s z u} (i : TaggedBy M F C r s z) (j : TaggedBy M F C r s u) :
    z = u := by
  obtain ⟨_,_,a,b⟩ := i
  obtain ⟨_,_,c,t⟩ := j
  rw [func_single d.index.1 c a] at t
  exact func_single d.code.1 b t

include U in
theorem Tags.total {r s} (i : r ∈ T) (j : s ∈ S) : ∃ z ∈ K, TaggedBy M F C r s z := by
  obtain ⟨n,a,_⟩ := d.index.1.2 _ j
  have t := (pair_mem_prod.mp (d.index.1.1 a)).2
  obtain ⟨z,b,_⟩ := d.code.1.2 _ (pair_mem_prod.mpr ⟨i,t⟩)
  exact ⟨z,(pair_mem_prod.mp (d.code.1.1 b)).2,_,U.down d.codomain t,a,b⟩

def Labels (M T K S F C P A H : ZFSet.{u}) :=
  relation T K (fun r z => ∃ s ∈ S, Profile M omega K P A H r s ∧ TaggedBy M F C r s z)

include U in
theorem Tags.labels_in (hw : omega ∈ M) (hp : P ∈ M) (ha : A ∈ M) (hh : H ∈ M) :
    Labels M T K S F C P A H ∈ M := by
  have v := ((((((two d.first d.second).cons d.seq.1).cons (U.down hw omega_zero)).cons hw).cons
    hh).cons ha).cons hp
  have w := (v.cons d.codomain).cons d.domain
  apply relation_mem U d.domain d.codomain v
  exact Test.someIn U (parameter w 7).up.up
    ((Test.every U (parameter w 5).up.up.up (Test.every U (parameter w 1).up.up.up.up
      ((Test.edge U Slot.new.up Slot.new Slot.new.up.up).iff
      (paddedTest U (parameter w 2).up.up.up.up.up (parameter w 3).up.up.up.up.up
        (parameter w 4).up.up.up.up.up Slot.new.up.up.up.up Slot.new.up Slot.new
        (parameter w 6).up.up.up.up.up)))).and
      (taggedTest U (parameter w 8).up.up.up (parameter w 9).up.up.up Slot.new.up.up
        Slot.new Slot.new.up))

include U in
theorem Tags.label_func (hw : omega ∈ M) (z : ∅ ∈ K) (hp : P ∈ M) (ha : A ∈ M) (hh : H ∈ M)
    (f : IsFunc E K H)
    (uniq : ∀ e z r n, pair e r ∈ P → pair z r ∈ P → pair e n ∈ A → pair z n ∈ A → e = z) :
    IsFunc T K (Labels M T K S F C P A H) := by
  unfold Labels
  refine ⟨fun _ h => (mem_sep.mp h).1,fun r t => ?_⟩
  obtain ⟨s,sy,u⟩ := profile_exists U hw d.codomain z d.seq
    (P := P) (A := A) hp ha hh f (U.down d.domain t)
    (fun e z n => uniq e z r n)
  obtain ⟨y,k,v⟩ := d.total U t sy
  refine ⟨y,rel_mem.mpr ⟨t,k,s,sy,u,v⟩,fun y' q => ?_⟩
  obtain ⟨_,_,s',sy',u',v'⟩ := rel_mem.mp q
  rw [profile_unique d.seq sy' sy u' u] at v'
  exact d.single v' v

end IU1634.Internal
