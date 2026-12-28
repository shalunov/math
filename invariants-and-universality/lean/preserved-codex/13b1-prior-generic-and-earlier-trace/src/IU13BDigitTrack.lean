import IU13BDigitTwice

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}

theorem lines_iff (y : ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (StemCode.Bit M π h i j ↔ i = j)) :
    Lines M π h d G ι t' ↔ Transport ι (Stream M d G) (SetOf N t') := by
  have k (i) (hi : M.mem i M.omega) : Scan M π h (Stream M d G) i ↔ i ∈ Stream M d G := by
    constructor
    · rintro ⟨j,hj,w⟩
      exact ((y _ _ hi hj.1).mp w).symm ▸ hj
    exact fun h => ⟨i,h,(y _ _ hi hi).mpr rfl⟩
  constructor
  · rintro ⟨r,a⟩
    refine ⟨fun _ l => l.1,?_⟩
    intro n
    constructor
    · intro v
      obtain ⟨i,hi,rfl⟩ := (Reading.digit ι _).mp ((N.laws.power_spec _ _).mp r _ v)
      exact ⟨_,(k i hi).mp ((a _ hi).mp v),rfl⟩
    rintro ⟨i,m,rfl⟩
    exact (a _ m.1).mpr ((k i m.1).mpr m)
  intro e
  refine ⟨(N.laws.power_spec _ _).mpr ?_,fun i hi => (e.member i).trans (k i hi).symm⟩
  intro n v
  obtain ⟨i,hi,rfl⟩ := (e.2 n).mp v
  exact (Reading.digit ι _).mpr ⟨i,hi.1,rfl⟩

def Readback (M : ZFCModel.{0}) (T C E b t π v d : M.obj) :=
  ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T C E Z → Visible ι I Z →
    Z.Nonempty → Transport ι (Stream M d Z) (SetOf N (interpret N I (ι.j t))) ∧
      Lines M π v d Z ι (interpret N I (ι.j b))

theorem Twice.read (h : Twice M C E D b t w) (g : Grid M π)
    (w₀ : Original M π v w) (o' : Ordered M C E) (s : M.sub D T) :
    ∃ A d, M.Map d M.omega A ∧ Readback M T C E b t π v d := by
  obtain ⟨o,A,d,R,S,p,m,c,l,y,z⟩ := h
  obtain rfl := only p
  obtain ⟨u,k⟩ := diagonal g
  obtain ⟨R₀,e,r⟩ := w₀
  refine ⟨A,d,m,?_⟩
  intro N ι I Z a j nz
  exact ⟨(lines_iff k).mp (z.read (l.as_bits k) m a j nz o' s),
    y.read (e.transfer c r) m a j nz o' s⟩

end IU13B1.Digit
