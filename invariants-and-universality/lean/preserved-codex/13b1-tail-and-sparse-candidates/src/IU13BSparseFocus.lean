import IU13BSparseRefine
import IU13BSparseMismatch

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
variable (L : Presentation P) {yes : Bool} {θ : Formula}
open IU11121.Forcing.Syntax
open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
def Focus (L : Presentation P) (h r K f U b D q : M.obj)
    (yes : Bool) (θ : Formula) (w x y : M.obj) :=
  real M x ∧ real M y ∧ ¬M.mem x D ∧ ¬Can M yes L.carrier L.edges r K f U b x y ∧
    ∃ T' C' E' r' K' f' U' b' t' F, Decoded M yes θ w x y T' C' E' r' K' f' U' b' t' ∧
    M.mem t' F ∧ Induced M T' C' E' (SetOf M F) ∧ Evaluated (unit M) F yes r' K' f' U' b' x y ∧
    (∀ (N : ZFCModel.{0}) (j : Inclusion M N) Z I, Induced M T' C' E' Z → Visible j I Z →
      real N (interpret N I (j.j b'))) ∧
    ∃ p, Refines P p q ∧ ∀ {G}, ∀ g : Generic P G, p ∈ G →
      let N := extension L g
      let j := checkInclusion L g
      N.mem (g.name r) (g.name K) ∧ N.atPair (g.name f) (j.j x) (j.j y) ∧
      ¬sign yes (N.atPair (g.name U) (g.name b) (j.j x)) ∧
      ∀ Z I, Induced M T' C' E' Z → Visible j I Z → t' ∈ Z →
        let read := fun t => interpret N I (j.j t)
        Evaluated j I yes r' K' f' U' b' x y ∧
        (Difference N (read b') (g.name b) ∨
          ¬(N.atPair (read U') (read b') (j.j x) ↔
            SyntaxTree.Evaluates N N.omega (N.power N.omega) (j.j h) (j.j M.empty)
              (j.j (M.succ M.one)) (j.j M.empty) (read b') (j.j x)))


theorem focus {φ : Formula} (c : Certified M θ φ)
    (z : Collision L h r K f U b D q yes φ w x y) :
    Focus L h r K f U b D q yes θ w x y := by
  obtain ⟨a,b₀,c₀,no,T',C',E',u,v,f',U',b',t',F,d,i,g,e₀,p,l,r₀⟩ := z
  refine ⟨a,b₀,c₀,no,T',C',E',u,v,f',U',b',t',F,(c.decoded d).1,i,g,e₀,
    fun _ _ _ _ m s => c.read_real d m s,p,l,?_⟩
  intro G z m
  obtain ⟨r₁,r₂,r₃,r₄⟩ := r₀ z m
  refine ⟨r₁,r₂,r₃,?_⟩
  intro Z I j s u₀
  have k := r₄ Z I j s u₀
  exact ⟨k.1,k.2.resolve_left (not_not.mpr (c.read_real d j s))⟩

theorem scrutinize [Countable M.obj] (hb : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b))
    (h₀ : ∀ θ : Formula, ∀ w, real M w → (∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w)) →
      ∃ yes x y, Collision L h r K f U b D q yes θ w x y)
    (hw : real M w) (v : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w)) :
    ∃ yes x y, Focus L h r K f U b D q yes θ w x y := by
  obtain ⟨φ,c⟩ := certifies M θ
  obtain ⟨s,x,y,z⟩ := h₀ φ w hw (fun x y i j => c.1 _ ⟨v _ _ i j,_,screen L hb⟩)
  exact ⟨s,x,y,focus L c z⟩

end IU13B1.Sparse
