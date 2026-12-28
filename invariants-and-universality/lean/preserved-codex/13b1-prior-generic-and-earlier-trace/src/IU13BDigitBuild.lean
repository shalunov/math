import IU13BDigitTrack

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

theorem page [Countable M.obj] (L : Presentation P) (m : M.Map d M.omega A)
    (a : ∀ {G}, ∀ g : Generic P G, Lines M π v d G (checkInclusion L g) (g.name b))
    (h : Binary M π v R) : Page M M.omega L.carrier L.edges (M.power L.carrier) d R b := by
  obtain ⟨j,k⟩ := Motion.matrix M L.carrier d π v
  refine ⟨j,(table_iff h).mpr k,echoes L ?_⟩
  intro G g
  obtain ⟨p,hp⟩ := g.nonempty
  have vv : Visible (checkInclusion L g) (filterObj L g) G := filter_mem L g
  obtain ⟨y,x⟩ := Motion.read_matrix vv hp (full_induced L g M.empty) m k
  rw [interpret_name] at y
  apply real_digit L g (a g).1 y
  intro i hi
  have q := x i hi
  rw [interpret_name] at q
  exact ((a g).2 _ hi).trans q.symm

theorem build [Countable M.obj] (L : Presentation P) (m : M.Map d M.omega A)
    (g₀ : Grid M π)
    (a : ∀ {G}, ∀ g : Generic P G, Transport (checkInclusion L g)
      (Stream M d G) (SetOf (extension L g) (g.name t)) ∧
        Lines M π v d G (checkInclusion L g) (g.name b)) :
    ∃ w, real M w ∧ Original M π v w ∧ Twice M L.carrier L.edges (M.power L.carrier) b t w := by
  obtain ⟨w,R,hw,c,z⟩ := binary M π v
  have ticks : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ k =>
    ⟨_,rfl,M.laws.infinity.1.2 _ k⟩⟩
  obtain ⟨S,r⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun e => e 0 = e 1) (by int16410)
  change M.Rel _ _ S (fun x y => x = y) at r
  have ds : Diagonal M M.omega S := ⟨fun _ i => (r.2 _ _ i i).mpr rfl,
    fun _ _ i j => (r.2 _ _ i j).mp⟩
  obtain ⟨u,k⟩ := diagonal g₀
  exact ⟨w,hw,⟨R,c,z⟩,_,A,d,R,S,ticks,m,c,ds,page L m (fun g => (a g).2) z,
    page L m (fun g => (lines_iff k).mpr (a g).1) (ds.as_bits k)⟩

end IU13B1.Digit
