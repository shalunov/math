import IU13BBoundDense

namespace IU13B1.Bound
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

open InternalTree.SyntaxAll
variable {α β : Property} {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop} {env : Env M}


theorem sign_mem (yes : Bool) (i j : Nat) :
    Portable (fun M s => sign yes (M.mem (s i) (s j))) := by
  let W := fun (M : ZFCModel.{0}) (E D p : M.obj) (s : Env M) =>
    Assertion M yes E D p (s i) (s j)
  have d : OpenTest W := by
    intro V E D p r
    cases yes
    · exact upOpposes V E D p (r i) (r j)
    exact upAffirms V E D p (r i) (r j)
  refine ⟨?_,Densely W,upDense d,?_,?_⟩
  · cases yes
    · exact notF (memF i j)
    exact memF i j
  · intro V _ O B p s a
    apply dense B d
    intro G g m q h
    obtain ⟨u,k,t⟩ := (holds_sign B g yes (s i) (s j)).mp (a g m)
    obtain ⟨r,_,e,l⟩ := g.directed _ h _ k
    exact ⟨r,(B.edge _ _).mpr e,(assertion (ordered B) yes).mpr (lower_sign B yes t l)⟩
  intro V N ι I G C E D p s h v m a
  obtain ⟨r,j,t⟩ := h.hit m a
  exact signed_value h v j t

theorem mem (i j : Nat) : Portable (fun M s => M.mem (s i) (s j)) := sign_mem true i j

theorem nmem (i j : Nat) : Portable (fun M s => ¬M.mem (s i) (s j)) := sign_mem false i j

theorem conj (a : Portable α) (b : Portable β) :
    Portable (fun M s => α M s ∧ β M s) := by
  obtain ⟨u,W,e,l,z⟩ := a
  obtain ⟨v,F,f,k,t⟩ := b
  exact ⟨con u v,fun M E D p s => W M E D p s ∧ F M E D p s,
    fun V E D p r => (e V E D p r).both (f V E D p r),
    fun B p s h => ⟨l B p s (fun g i => (h g i).1),k B p s (fun g i => (h g i).2)⟩,
    fun s h m i a => ⟨z s h m i a.1,t s h m i a.2⟩⟩

end IU13B1.Bound
