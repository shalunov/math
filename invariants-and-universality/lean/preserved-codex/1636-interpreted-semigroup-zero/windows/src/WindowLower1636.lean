import WindowResize1636

/-! The forbidden family may be indexed by any smaller ordinal. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A} {P : Obj U}

theorem MissingPattern.lower (h : MissingPattern P) : LowerPatterns P := by
  intro I hi B C D avoid display
  let X := card U lam
  let Y := product X X
  obtain ⟨G,s,c⟩ := partial_smaller hi
  obtain ⟨B',b⟩ := reindex_relation I X G B Y
  obtain ⟨C',a⟩ := reindex_relation I X G C Y
  obtain ⟨D',d⟩ := reindex_relation I X G D (product X Y)
  refine h B' C' D' ?_ ?_
  · intro j hj x y z w ex ez ew f
    obtain ⟨_,_,i,ii,ei,k⟩ := (b ..).mp ex
    exact avoid i ii x y z w k ((a.at s hj ii ei _).mp ez).2
      ((a.at s hj ii ei _).mp ew).2 ((d.at s hj ii ei _).mp f).2
  · intro S hs
    obtain ⟨i,ii,u,g,l,t⟩ := display S hs
    obtain ⟨j,hj,ej⟩ := c i ii
    refine ⟨j,hj,u,g,?_,?_⟩
    · intro ξ v k p x w ex ew
      have edge := l ξ v k p x w ex ew
      have m : opair x w ∈ Y := (pair_iff U ..).mpr ⟨(g.bounds ex).2,(g.bounds ew).2⟩
      exact ⟨fun ne => (b.at s hj ii ej _).mpr ⟨m,edge.1 ne⟩,
        fun yes => (a.at s hj ii ej _).mpr ⟨m,edge.2 yes⟩⟩
    · intro ξ v r k p q e n x z w ex ez ew
      have m : opair x (opair z w) ∈ product X Y :=
        (pair_iff U ..).mpr ⟨(g.bounds ex).2,(pair_iff U ..).mpr
          ⟨(g.bounds ez).2,(g.bounds ew).2⟩⟩
      exact (d.at s hj ii ej _).mpr ⟨m,t ξ v r k p q e n x z w ex ez ew⟩
end IU.Model1636.Extension
