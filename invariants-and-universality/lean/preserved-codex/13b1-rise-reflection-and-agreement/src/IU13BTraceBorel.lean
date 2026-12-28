import IU13BTraceCut
import RiseReaderData

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

/-- The guard name is the actual Borel event and the value name is the
scanner at the actual input tape, in every generic extension. -/
theorem genuine_borel (s : Resolved L A b π τ d r v X Y p q t K y)
    (i : M.mem d (IU13B2.Dyadic.C M)) :
    ∃ n, M.mem n M.omega ∧ M.app b n = p ∧
      (∃ D F, ReaderData M π d r X Y v n D F) ∧
      ∀ {G}, ∀ g : Generic P G,
        let E := extension L g
        let j := checkInclusion L g
        E.mem (g.name t) (IU13B2.Dyadic.C E) ∧
          ∃ F, ReaderData E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j v) (j.j n)
            (g.name K) F ∧ E.app F (g.name t) = g.name y := by
  obtain ⟨n,l,k,w⟩ := s.2.2
  refine ⟨n,l,k,reader_data _ _ _ _ _ _ i,?_⟩
  intro G g E j
  obtain ⟨m,h,a,z⟩ := w g
  have e : E.mem (g.name t) (IU13B2.Dyadic.C E) := by
    apply (E.laws.power_spec _ _).mpr
    intro x u
    obtain ⟨i,r,rfl⟩ := (m.2 _).mp u
    rw [←j.natural,j.mem]
    exact m.1 _ r
  obtain ⟨D,F,c,d',u,q⟩ := reader_data (j.j π) (j.j r) (j.j X) (j.j Y) (j.j v) (j.j n) (old_real j i)
  have eq : g.name K = D := by
    apply E.laws.ext
    intro x
    refine (h _).trans ?_
    exact ⟨fun v => (d' _ v.1).mpr v.2,fun r =>
      ⟨c.1 _ r,(d' _ (c.1 _ r)).mp r⟩⟩
  refine ⟨e,F,eq.symm ▸ (show ReaderData E _ _ _ _ _ _ _ D F from ⟨c,d',u,q⟩),?_⟩
  apply E.laws.ext
  intro x
  by_cases l : E.mem x E.omega
  · obtain ⟨i,k,rfl⟩ := (digit j _).mp l
    exact (q _ e _ l).trans ((m.scan i).trans (z _ k).symm)
  exact iff_of_false (fun h' => l ((E.laws.power_spec _ _).mp (u.1.2 _ e).1 _ h'))
    (fun h' => l ((E.laws.power_spec _ _).mp a _ h'))

end IU13B1.TraceName
