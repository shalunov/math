import IU13BTraceMarked
import IU13BTraceOrigin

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

def BaseGraph (L : Presentation P) (Q R f : M.obj) :=
  ∀ {G}, ∀ g : Generic P G, ∀ x y, real M x → real M y →
    ((extension L g).atPair (g.name f) (check L g x) (check L g y) ↔
      ∃ r ∈ G, Mark M Q R r (M.ordered x y))

theorem base_graph (Q R : M.obj) : ∃ f, BaseGraph L Q R f := by
  obtain ⟨A,h⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨U,w⟩ := marks Q R A L.carrier
  obtain ⟨f,k⟩ := marked L A U
  refine ⟨f,?_⟩
  intro G g x y hx hy
  let e := checkInclusion L g
  have t := (h _).mpr ⟨x,y,hx,hy,rfl⟩
  change g.mem ((extension L g).ordered (e.j x) (e.j y)) (g.name f) ↔ _
  rw [←e.ordered]
  apply (k g _).trans
  constructor
  · rintro ⟨l,_,a,r,i,m⟩
    have d : l = M.ordered x y := e.inj _ _ a
    subst l
    exact ⟨_,i,(w.2 _ _ t ((L.valid _).mpr (g.valid _ i))).mp m⟩
  rintro ⟨r,i,m⟩
  exact ⟨_,t,rfl,_,i,(w.2 _ _ t ((L.valid _).mpr (g.valid _ i))).mpr m⟩

end IU13B1.TraceName
