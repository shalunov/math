import SequenceBits1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {K T P A H S : ZFSet.{u}}

def FaceEntry (M P A H r n z : ZFSet.{u}) :=
  ∃ e ∈ M, pair e r ∈ P ∧ pair e n ∈ A ∧ pair e z ∈ H

def Padded (M P A H r n z : ZFSet.{u}) :=
  FaceEntry M P A H r n z ∨ (z = ∅ ∧ ¬ ∃ w ∈ M, FaceEntry M P A H r n w)

def Profile (M W K P A H r s : ZFSet.{u}) :=
  ∀ n ∈ W, ∀ z ∈ K, pair n z ∈ s ↔ Padded M P A H r n z

variable {V : Type (u+1)} {e : Env M V} {p a h r n z d s k w : V → ZFSet.{u}}

def entryTest (hp : Slot e p) (ha : Slot e a) (hh : Slot e h) (hr : Slot e r)
    (hn : Slot e n) (hz : Slot e z) :
    Test e (fun v => FaceEntry M (p v) (a v) (h v) (r v) (n v) (z v)) :=
  Test.ex ((Test.edge U Slot.new hr.up hp.up).and
    ((Test.edge U Slot.new hn.up ha.up).and (Test.edge U Slot.new hz.up hh.up)))

def paddedTest (hp : Slot e p) (ha : Slot e a) (hh : Slot e h) (hr : Slot e r)
    (hn : Slot e n) (hz : Slot e z) (hd : Slot e d) :
    Test e (fun v => FaceEntry M (p v) (a v) (h v) (r v) (n v) (z v) ∨
      (z v = d v ∧ ¬ ∃ u ∈ M, FaceEntry M (p v) (a v) (h v) (r v) (n v) u)) :=
  (entryTest U hp ha hh hr hn hz).or ((Test.eq hz hd).and
    (Test.ex (entryTest U hp.up ha.up hh.up hr.up hn.up Slot.new)).not)

include U in
theorem profile_exists (hw : omega ∈ M) (hk : K ∈ M) (hk' : ∅ ∈ K)
    (hs : Sequences M omega K S) (hp : P ∈ M) (ha : A ∈ M) (hh : H ∈ M)
    {E} (f : IsFunc E K H) {r} (hr : r ∈ M)
    (uniq : ∀ e z n, pair e r ∈ P → pair z r ∈ P → pair e n ∈ A → pair z n ∈ A → e = z) :
    ∃ s ∈ S, Profile M omega K P A H r s := by
  let D := relation omega K (Padded M P A H r)
  have v := (((two hh hr).cons ha).cons hp).cons (U.down hw omega_zero)
  have u := (v.cons hk).cons hw
  have dm : D ∈ M := relation_mem U hw hk v
    (paddedTest U (parameter u 3).up.up (parameter u 4).up.up (parameter u 5).up.up
      (parameter u 6).up.up Slot.new.up Slot.new (parameter u 2).up.up)
  refine ⟨D,(hs.2 D).mpr ⟨dm,fun _ t => (mem_sep.mp t).1,?_⟩,fun n i z j =>
    rel_mem.trans ((and_iff_right i).trans (and_iff_right j))⟩
  intro n i
  by_cases l : ∃ z ∈ M, FaceEntry M P A H r n z
  · obtain ⟨z,zm,e,em,p,a,q⟩ := l
    have b := (pair_mem_prod.mp (f.1 q)).2
    have t : FaceEntry M P A H r n z := ⟨e,em,p,a,q⟩
    refine ⟨z,rel_mem.mpr ⟨i,b,.inl t⟩,fun y w => ?_⟩
    obtain ⟨u,_,p',a',q'⟩ := (rel_mem.mp w).2.2.resolve_right
      (fun d => d.2 ⟨z,zm,t⟩)
    exact func_single f (uniq _ _ _ p' p a' a ▸ q') q
  refine ⟨∅,rel_mem.mpr ⟨i,hk',.inr ⟨rfl,l⟩⟩,fun y w => ?_⟩
  obtain ⟨_,yK,t⟩ := rel_mem.mp w
  exact (t.resolve_left (fun b => l ⟨_,U.down hk yK,b⟩)).1

theorem profile_unique {r s t} (hs : Sequences M omega K S)
    (u : s ∈ S) (v : t ∈ S) (a : Profile M omega K P A H r s)
    (b : Profile M omega K P A H r t) : s = t := by
  apply ZFSet.ext
  intro x
  constructor
  · intro k
    obtain ⟨n,i,z,j,rfl⟩ := mem_prod.mp (((hs.2 _).mp u).2.1 k)
    exact (b n i z j).mpr ((a n i z j).mp k)
  intro k
  obtain ⟨n,i,z,j,rfl⟩ := mem_prod.mp (((hs.2 _).mp v).2.1 k)
  exact (a n i z j).mpr ((b n i z j).mp k)

end IU1634.Internal
