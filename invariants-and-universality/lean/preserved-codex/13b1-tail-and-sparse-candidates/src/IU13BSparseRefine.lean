import IU13BSparseRealValue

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

def Certified (M : ZFCModel.{0}) (θ φ : Formula) :=
  (∀ s, (θ.holds M.mem s ∧ ∃ D, Screen M (s 6) (s 5) D (s 0)) → φ.holds M.mem s) ∧
    ∀ T, M.isTrans T → ∀ s, Inside M T s → Candidate.Sat M T M.mem s φ →
      Candidate.Sat M T M.mem s θ ∧ ∃ D, M.mem D T ∧ Screen M (s 6) (s 5) D (s 0)

theorem certifies (M : ZFCModel.{0}) (θ : Formula) : ∃ φ, Certified M θ φ := by
  obtain ⟨ψ,d,l⟩ := upScreen M 7 6 0 1
  refine ⟨both θ (ex ψ),?_,?_⟩
  · rintro s ⟨u,D,v⟩
    exact (holds_both _ _ _ _).mpr ⟨u,(holds_ex _ _ _).mpr ⟨_,(d (push D s)).mpr v⟩⟩
  intro T t s m n
  obtain ⟨a,b⟩ := (sat_both _ _ _ _ _).mp n
  obtain ⟨D,h,e⟩ := (sat_ex _ _ _ _).mp b
  exact ⟨a,D,h,l _ t _ (extend m h) e⟩

theorem Certified.decoded {φ : Formula} (a : Certified M θ φ)
    (d : Decoded M yes φ w x y T C E r K f U b t) :
    Decoded M yes θ w x y T C E r K f U b t ∧ ∃ D, M.mem D T ∧ Screen M C E D b := by
  obtain ⟨tr,n,o,i,j,k,c,e,h,l,m,u,z,v,s,g,t'⟩ := d
  have ins : Inside M T (data M C E r K f U b x y w) := by
    rintro (_|_|_|_|_|_|_|_|_|_)
    · exact z
    · exact u
    · exact m
    · exact l
    · exact h
    · exact e
    · exact c
    · exact i
    · exact j
    exact k
  obtain ⟨h₁,h₂⟩ := a.2 _ tr _ ins s
  exact ⟨⟨tr,n,o,i,j,k,c,e,h,l,m,u,z,v,h₁,g,t'⟩,h₂⟩

theorem Certified.read_real {φ : Formula} (a : Certified M θ φ)
    (d : Decoded M yes φ w x y T C E r K f U b t)
    (l : Induced M T C E G) (v : Visible ι I G) :
    real N (interpret N I (ι.j b)) := by
  obtain ⟨_,D,h,e⟩ := a.decoded d
  obtain ⟨tr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := d
  exact screen_value (l.localize g (tr _ h)) v e

end IU13B1.Sparse
