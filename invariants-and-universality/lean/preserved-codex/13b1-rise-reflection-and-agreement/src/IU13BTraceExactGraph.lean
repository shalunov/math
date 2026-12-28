import IU13BTraceAssignment
import IU13BTraceZero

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

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- The actual first-generic function, read at every old pair, is
exactly the table, including triples admitted by upward closure. -/
theorem graph_at (s : Cross.Stage M S L₀ T D Q R M.empty)
    (g : Generic (internalOrder s.it.orderOn) G) (A : Stock (s.world g))
    (tab : DyadicTables T D M.empty s.site (s.before g) A)
    (z : Generic (tripleOrder A) (s.active g A)) (x y : M.obj) :
    let e := checkInclusion s.site (s.before g)
    let b := factor_first z
    (Ext b).atPair (IU13B2.Dyadic.F b) (ck b (e.j x)) (ck b (e.j y)) ↔
      ∃ r ∈ G, Mark M Q R r (M.ordered x y) := by
  intro e b
  apply (f_bit b _ _).trans
  obtain ⟨val,onto⟩ := root_name s g
  constructor
  · rintro ⟨p,⟨q,⟨d,r,h,v,j,l⟩,u⟩,a⟩
    obtain ⟨i,c,m,k,w,f⟩ := (show Triple A ((s.before g).name v) from l.1)
    rw [f] at l
    have i₀ := (first_of_step l).trans u
    have t : (s.world g).atPair i (e.j x) (e.j y) := i₀.2.2 _ a
    obtain ⟨i,rfl⟩ := onto i
    obtain ⟨c,rfl⟩ := onto c
    exact ⟨r,h.1,h.2,v,i,c,j,e.inj _ _ ((val v).trans (f.trans (e.ordered _ _).symm)),
      (e.graph _ _ _).mp t⟩
  rintro ⟨r,h,i,v,p,d,t,k,w⟩
  have m := s.active_name g A tab (p := r) ⟨h,i⟩ t
  rw [←val v,k,e.ordered] at m
  exact ⟨_,projects z m,(e.graph _ _ _).mpr w⟩

end IU13B1.TraceName
