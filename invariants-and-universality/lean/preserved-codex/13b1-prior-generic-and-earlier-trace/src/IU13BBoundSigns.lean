import IU13BBoundItem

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
variable {Φ : (N : ZFCModel.{0}) → Env N → N.obj → Prop}
variable {Ψ : (N : ZFCModel.{0}) → Env N → N.obj → N.obj → Prop}


theorem present (l : real M x) (z : Tree M M.omega h t r R) (w : Candidate.Founded M R)
    (n : M.mem i M.omega) (b : Candidate.Bit M h g r u i)
    (d : Item M true M.omega R i x) :
    SyntaxTree.Evaluates M M.omega (M.power M.omega) h t g u r x := by
  obtain ⟨a,v⟩ := Candidate.total w n
  obtain ⟨U,y⟩ := SyntaxTree.total M.omega (M.power M.omega) a
  exact ⟨_,⟨R,i,a,⟨n,b,fun j k p q => z j p k q,w⟩,v,y⟩,
    (Item.test true w (z.matching z) n l v y).mp d⟩

theorem answers_iff (yes : Bool) (l : real M x) :
    Answers M yes M.omega h t g u r x ↔
      sign yes (SyntaxTree.Evaluates M M.omega (M.power M.omega) h t g u r x) := by
  cases yes
  · constructor
    · rintro ⟨S,k,d⟩ ⟨U,⟨R,i,a,⟨n,b,z,w⟩,v,y⟩,m⟩
      have a' : Tree M M.omega h t r R := fun j p q s => z j q p s
      have eq := a'.matching k
      have f := SyntaxTree.rise (Sparse.unit M) w eq
      rcases d with u|u
      · exact broken.mp u f
      exact ((Item.test false w eq n l v y).mp ((u i n).resolve_left (not_not.mpr b))) m
    intro a
    obtain ⟨R,_,q⟩ := Candidate.decode M h t r
    have k : Tree M M.omega h t r R := fun i n j l => q i j n l
    refine ⟨R,k,?_⟩
    by_cases w : Candidate.Founded M R
    · refine Or.inr ?_
      intro i hi
      by_cases b : Candidate.Bit M h g r u i
      · obtain ⟨c,v⟩ := Candidate.total w hi
        obtain ⟨U,y⟩ := SyntaxTree.total M.omega (M.power M.omega) c
        exact Or.inr ⟨_,_,_,v,l,y,fun m => a ⟨_,⟨R,i,c,⟨hi,b,q,w⟩,v,y⟩,m⟩⟩
      exact Or.inl b
    exact Or.inl (broken.mpr w)
  constructor
  · rintro ⟨R,k,w,i,n,b,d⟩
    exact present l k (ranked.mp w) n b d
  rintro ⟨U,⟨R,i,a,⟨n,b,z,w⟩,v,y⟩,m⟩
  exact ⟨R,fun j p q s => z j q p s,ranked.mpr w,i,n,b,_,_,_,v,l,y,m⟩

end IU13B1.Bound
