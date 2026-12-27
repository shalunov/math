import IU4102FiniteRawTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}

/-- Positive finite intersections of actual row tests suffice. The
two disjoint layers of the code implement complements and conjunctions. -/
theorem FiniteRead.borel (H : ZF V) (hw : omega w) (ad : AD w)
    (finite : FiniteRead w O r) : Borel w O O r := by
  obtain ⟨σ,τ,gσ,iσ,gτ,iτ,apart⟩ := historyLayers H hw ad
  obtain ⟨L,mL,rL⟩ := matrixSet H w (LAtom σ)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (lAtomF 4 1 0))))))
    (push w (fun _ => σ)) (by intro; simp only [exS,andS,sat,pairS,lAtomS,push])
  obtain ⟨E,mE,rE⟩ := matrixSet H w (EConjunction σ τ)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (eConjunctionF 4 5 1 0))))))
    (push w (push σ (fun _ => τ))) (by intro; simp only [exS,andS,sat,pairS,eConjunctionS,push])
  obtain ⟨M,mM,rM⟩ := matrixSet H w (MOutput O r τ)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (mOutputF 4 5 6 1 0))))))
    (push w (push O (push r (fun _ => τ)))) (by intro; simp only [exS,andS,sat,pairS,mOutputS,push])
  have leaf {k i : V} (ki : val σ k i) (j : V) (ij : val E i j) : False := by
    obtain ⟨_,_,h,_,_,hi,_⟩ := (rE i j).mp ij
    exact apart k h i ki hi
  have wf : Founded w E := by
    intro D _ ne
    obtain ⟨i,hd⟩ := Classical.byContradiction
      (fun h' : ¬ ∃ i, i ∈ D => ne fun i id => h' ⟨i,id⟩)
    by_cases live : ∃ j, val E i j ∧ j ∈ D
    · obtain ⟨j,ij,jd⟩ := live
      obtain ⟨_,_,_,_,_,_,_,kj⟩ := (rE i j).mp ij
      exact ⟨j,jd,fun n jn => (leaf kj n jn).elim⟩
    exact ⟨i,hd,fun j ij jd => live ⟨j,ij,jd⟩⟩
  refine ⟨E,L,M,mE,mL,mM,wf,?_⟩
  intro x y xy
  obtain ⟨t,ev⟩ := evalExists H mE wf O L x
  have neg {k i : V} (ki : val σ k i) : i ∈ t ↔ ¬ row O k x := by
    obtain ⟨kw,iw⟩ := typed gσ ki
    rw [ev.2 i iw]
    constructor
    · exact fun h' ok => h'.1 ⟨k,(rL i k).mpr ⟨iw,kw,ki⟩,ok⟩
    · intro no
      refine ⟨?_,fun ⟨j,ij,_⟩ => leaf ki j ij⟩
      rintro ⟨j,ij,ok⟩
      exact no ((iσ j k i ((rL i j).mp ij).2.2 ki) ▸ ok)
  have pos {h i : V} (hi : val τ h i) : i ∈ t ↔ RowTest O h x := by
    obtain ⟨⟨_,_,gh⟩,iw⟩ := typed gτ hi
    rw [ev.2 i iw]
    constructor
    · intro good n k nk
      apply Classical.byContradiction
      intro no
      obtain ⟨j,kj⟩ := total gσ (typed gh nk).2
      exact good.2 ⟨j,(rE i j).mpr ⟨iw,(typed gσ kj).2,h,n,k,hi,nk,kj⟩,(neg kj).mpr no⟩
    · intro test
      refine ⟨fun ⟨k,ik,_⟩ => apart k h i ((rL i k).mp ik).2.2 hi,?_⟩
      rintro ⟨j,ij,jt⟩
      obtain ⟨_,_,g,n,k,gi,nk,kj⟩ := (rE i j).mp ij
      exact (neg kj).mp jt (test n k ((iτ g h i gi hi) ▸ nk))
  refine ⟨t,ev,?_⟩
  intro k kw
  constructor
  · intro ky
    obtain ⟨h,hh,test,ok⟩ := finite x y k xy kw ky
    obtain ⟨i,hi⟩ := total gτ hh
    have iw := (typed gτ hi).2
    exact ⟨i,iw,(rM k i).mpr ⟨kw,iw,h,hi,ok⟩,(pos hi).mpr test⟩
  · rintro ⟨i,_,ki,it⟩
    obtain ⟨_,_,h,hi,ok⟩ := (rM k i).mp ki
    exact ok x y xy ((pos hi).mp it)


end IU4102.Native
