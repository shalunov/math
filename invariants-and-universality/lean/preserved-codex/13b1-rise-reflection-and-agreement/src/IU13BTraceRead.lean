import IU13BTraceStream

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree.Reading
open IU13B.ModelBT.Wadge.Projective.Short
variable {π τ : M.obj}

/-- Uniform ground names for exactly the tape, guard and digital scanner
of a given countable reader. Only the decisions on passing tapes are
needed. A real name is required to be real only below p. -/
theorem names (m : M.Map b M.omega A) (le : Refines P q p)
    (real : ∀ {G}, ∀ g : Generic P G, p ∈ G →
      (extension L g).mem (g.name τ) ((extension L g).power (extension L g).omega))
    (serves : ∀ {G}, ∀ g : Generic P G,
      let I := Stream M b G
      let J := n ∈ I ∧ Pass M π d r X Y I
      (q ∈ G → J) ∧ (J → p ∈ G) ∧ (J → ∀ i, M.mem i M.omega →
        (g.mem (check L g i) (g.name τ) ↔ Scan M π v I i))) :
    ∃ t K y, Reads L t K y τ p q ∧
      ∀ {G}, ∀ g : Generic P G,
        Transport (checkInclusion L g) (Stream M b G) (SetOf (extension L g) (g.name t)) ∧
        (∀ u, g.mem u (g.name K) ↔
          (extension L g).mem u ((extension L g).power (extension L g).omega) ∧
          Test (extension L g) (extension L g).omega (check L g π) (check L g d)
            (check L g r) (check L g X) (check L g Y) (check L g n) u) ∧
        (extension L g).mem (g.name y) ((extension L g).power (extension L g).omega) ∧
        ∀ i, M.mem i M.omega → (g.mem (check L g i) (g.name y) ↔ Scan M π v (Stream M b G) i) := by
  obtain ⟨t,u⟩ := transport L m
  obtain ⟨K,c⟩ := guard L π d r X Y n
  obtain ⟨y,w⟩ := scanned L m π v
  refine ⟨t,K,y,⟨le,?_⟩,fun g => ⟨(u g).2,c g,w g⟩⟩
  intro G g
  have e := (c g (g.name t)).trans (tested L g (u g).1 (u g).2 π d r X Y n)
  refine ⟨fun h => e.mpr ((serves g).1 h),?_⟩
  intro h
  have j := e.mp h
  have p₀ := (serves g).2.1 j
  refine ⟨p₀,(extension L g).laws.ext _ _ ?_⟩
  intro x
  by_cases a : (extension L g).mem x (extension L g).omega
  · obtain ⟨i,l,rfl⟩ := (digit (checkInclusion L g) _).mp a
    exact ((w g).2 i l).trans ((serves g).2.2 j i l).symm
  exact iff_of_false
    (fun k => a (((extension L g).laws.power_spec _ _).mp (w g).1 _ k))
    (fun k => a (((extension L g).laws.power_spec _ _).mp (real g p₀) _ k))

end IU13B1.TraceName
