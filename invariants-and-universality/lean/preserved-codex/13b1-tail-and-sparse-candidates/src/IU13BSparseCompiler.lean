import IU13BSparseStatement

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU11121.Forcing.Syntax
open IU13B.ModelBT.Wadge.Projective.Candidate

def Decoded (M : ZFCModel.{0}) (yes : Bool) (θ : Formula) (w x y T C E r K f U b t : M.obj) :=
  M.isTrans T ∧ M.Equinum M.omega T ∧ M.sub M.omega T ∧ M.mem x T ∧ M.mem y T ∧ M.mem w T ∧
    M.mem C T ∧ M.mem E T ∧ M.mem r T ∧ M.mem K T ∧ M.mem f T ∧ M.mem U T ∧ M.mem b T ∧
    M.mem t T ∧ Sat M T M.mem (data M C E r K f U b x y w) θ ∧ Ordered M C E ∧
    ∃ D, M.mem D T ∧ Evidence M yes C E D r K f U b x y t

def Report (M : ZFCModel.{0}) (yes : Bool) (θ : Formula) (w x y : M.obj) :=
  ∃ T C E r K f U b t, Decoded M yes θ w x y T C E r K f U b t

theorem compile (M : ZFCModel.{0}) (yes : Bool) :
    ∃ ψ : Formula, (∀ s, ψ.holds M.mem s ↔ Asserts M yes s) ∧
      ∀ θ x y w, Reports M θ ψ x y w → Report M yes θ w x y := by
  obtain ⟨φ,k,v⟩ := upOrder M 6 5
  obtain ⟨ζ,e,u⟩ := upEvidence M yes 8 7 0 6 5 4 3 2 9 10 1
  refine ⟨both φ (ex (ex ζ)),?_,?_⟩
  · intro s
    rw [holds_both,k,holds_ex]
    unfold Asserts
    apply and_congr_right
    intro o
    apply exists_congr
    intro t
    rw [holds_ex]
    constructor
    · rintro ⟨D,h⟩
      exact expand o ((e (push D (push t s))).mp h)
    intro z
    exact ⟨_,(e (push (M.power (s 6)) (push t s))).mpr ((evidence o yes).mpr z)⟩
  rintro θ x y w ⟨T,tr,z,l,hx,hy,hw,C,c,E,a,r,m,K,n,f,i,U,j,b,d,H,hψ⟩
  let s := data M C E r K f U b x y w
  have ins : Inside M T s := by
    rintro (_|_|_|_|_|_|_|_|_|n)
    · exact d
    · exact j
    · exact i
    · exact n
    · exact m
    · exact a
    · exact c
    · exact hx
    · exact hy
    exact hw
  obtain ⟨o,ht⟩ := (sat_both M T s _ _).mp hψ
  obtain ⟨t,it,hd⟩ := (sat_ex M T s _).mp ht
  obtain ⟨D,id,h⟩ := (sat_ex M T (push t s) _).mp hd
  exact ⟨T,C,E,r,K,f,U,b,t,tr,z,l,hx,hy,hw,c,a,m,n,i,j,d,it,H,v T tr s ins o,
    D,id,u _ tr _ (extend (extend ins it) id) h⟩

end IU13B1.Sparse
