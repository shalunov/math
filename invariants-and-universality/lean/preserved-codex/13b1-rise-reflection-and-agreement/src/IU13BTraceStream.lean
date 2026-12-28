import IU13BTraceGuard
import TreeAbsoluteFilter

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Reading
open IU16410.ZFCModel.Bank13B2
variable {π : M.obj}

theorem transport (m : M.Map b M.omega A) :
    ∃ t, ∀ {G}, ∀ g : Generic P G,
      (extension L g).mem (g.name t) ((extension L g).power (extension L g).omega) ∧
      Transport (checkInclusion L g) (Stream M b G) (SetOf (extension L g) (g.name t)) := by
  obtain ⟨t,u⟩ := tape L b m
  refine ⟨t,?_⟩
  intro G g
  refine ⟨((extension L g).laws.power_spec _ _).mpr ?_,fun _ h => h.1,?_⟩
  · intro x h
    obtain ⟨i,l,_,eq⟩ := (u g _).mp h
    exact (digit (checkInclusion L g) _).mpr ⟨_,l,eq⟩
  intro x
  refine (u g _).trans (exists_congr fun i => ?_)
  exact and_assoc.symm

theorem tested {t} (l : (extension L g).mem t ((extension L g).power (extension L g).omega))
    (w : Transport (checkInclusion L g) (Stream M b G) (SetOf (extension L g) t))
    (π d r X Y n : M.obj) :
    ((extension L g).mem t ((extension L g).power (extension L g).omega) ∧
      Test (extension L g) (extension L g).omega (check L g π) (check L g d)
        (check L g r) (check L g X) (check L g Y) (check L g n) t) ↔
      n ∈ Stream M b G ∧ Pass M π d r X Y (Stream M b G) := by
  exact (and_iff_right l).trans (and_congr (w.member n)
    (w.pass (π := π) (d := d) (r := r) (X := X) (Y := Y)))

theorem scanned (m : M.Map b M.omega A) (π v : M.obj) :
    ∃ y, ∀ {G}, ∀ g : Generic P G,
      (extension L g).mem (g.name y) ((extension L g).power (extension L g).omega) ∧
        ∀ i, M.mem i M.omega → (g.mem (check L g i) (g.name y) ↔ Scan M π v (Stream M b G) i) := by
  obtain ⟨y,k⟩ := bit_table L π v b m
  refine ⟨y,?_⟩
  intro G g
  refine ⟨((extension L g).laws.power_spec _ _).mpr ?_,?_⟩
  · intro x h
    obtain ⟨i,u,l,_⟩ := (k g _).mp h
    exact (digit (checkInclusion L g) _).mpr ⟨_,u,l⟩
  intro i u
  rw [k g]
  constructor
  · rintro ⟨j,_,eq,z,a,l,w⟩
    obtain rfl := (checkInclusion L g).inj j i eq
    exact ⟨z,⟨a,l⟩,w⟩
  rintro ⟨z,⟨a,l⟩,w⟩
  exact ⟨i,u,rfl,z,a,l,w⟩

end IU13B1.TraceName
