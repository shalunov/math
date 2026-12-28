import IU13BSparseSyntax
import IU13BSparseWitness

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

theorem upEvidence (M : ZFCModel.{0}) (yes : Bool) (C E D r K f U b x y t : Nat) :
    Up M (fun s => Evidence M yes (s C) (s E) (s D) (s r) (s K) (s f)
      (s U) (s b) (s x) (s y) (s t)) := by
  unfold Evidence
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.both (upCheck M (C+5) (x+5) 4)
  apply Up.both (upCheck M (C+5) (y+5) 3)
  apply Up.both (atom M (t+5) (C+5)).up
  apply Up.both (edge M (E+5) (t+5) 2).up
  apply Up.both (upOrdered M 1 2 4 3)
  apply Up.both (upOrdered M 0 2 (b+5) 4)
  apply Up.both (upAffirms M (E+5) (D+5) (t+5) (r+5) (K+5))
  apply Up.both (upAffirms M (E+5) (D+5) (t+5) 1 (f+5))
  cases yes
  · exact upOpposes M (E+5) (D+5) (t+5) 0 (U+5)
  exact upAffirms M (E+5) (D+5) (t+5) 0 (U+5)

theorem expand {yes : Bool} (o : Ordered M C E)
    (h : Evidence M yes C E D r K f U b x y t) :
    Certificate.Record M yes C E r K f U b x y t := by
  have m (p a b) : Affirms M E D p a b → Belongs M E p a b := by
    rintro ⟨z,z₀,R,h,e⟩
    exact ⟨z,z₀,R,h,fun q s t i v => (e q s t i v).imp (echo_step o) (echo_step o)⟩
  obtain ⟨u,v,p,i,j,a,c,d,e,l,n,x₀,y₀,z₀⟩ := h
  refine ⟨u,v,p,i,j,a,c,d,e,l,n,m _ _ _ x₀,m _ _ _ y₀,?_⟩
  cases yes
  · obtain ⟨R,k,g⟩ := z₀
    refine ⟨R,?_,g⟩
    intro p a b h w q e
    obtain ⟨X,_,l,z⟩ := k p a b h w
    obtain ⟨r,i,t⟩ := l q e
    rcases z r t with ⟨x,u,v⟩|⟨x,u,v⟩
    · exact .inl ⟨r,x,i,u,v⟩
    exact .inr ⟨r,x,i,u,v⟩
  exact m _ _ _ z₀

end IU13B1.Sparse
