import IU15125FMCentral
import IU15125FMFree
import IU15125FMPower
import IU15125FMBlock
import IU15125FMURep

/-! The uniform finite-size implication of Freese–McKenzie 10.15.
The 10.1 ultrafilter argument works on an arbitrary SI member.
The power argument of 10.14 is applied directly to that SI. Thus no
preliminary finiteness of its carrier is needed. -/

namespace InvariantsUniversality.ResidualDetector.Whole
universe u v
noncomputable section
open Filter

variable {σ : Signature.{v}} {A B I : Type u} [AlgebraOf σ A] [AlgebraOf σ B]
variable {E : Set (Equation σ)}

def principalCon (σ : Signature.{v}) {A : Type u} [AlgebraOf σ A] (a b : A) :
    Congruence σ A where
  Rel x y := ∀ c : Congruence σ A, c.Rel a b → c.Rel x y
  refl x c _ := c.refl x
  symm h c hc := c.symm (h c hc)
  trans h k c hc := c.trans (h c hc) (k c hc)
  compatible o _ _ h c hc := c.compatible o _ _ (fun i => h i c hc)

theorem CM.ultra (η : Set I → Congruence σ B) (hη : ∀ J K, η (J ∪ K) = η J ⊓ η K)
    (U : Ultrafilter I) (ψ θ : Congruence σ B) (h : ∀ J ∈ U, CM (η J) ψ θ) :
    CM (ultraCon η hη U) ψ θ := by
  let S := η '' {J | J ∈ U}
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨J,hJ,rfl⟩ _ ⟨K,hK,rfl⟩
    refine ⟨η (J ∩ K),⟨J ∩ K,?_,rfl⟩,kernel_antitone η hη Set.inter_subset_left,
      kernel_antitone η hη Set.inter_subset_right⟩
    exact Filter.inter_mem (f:=(U : Filter I)) hJ hK
  have hne : S.Nonempty := ⟨η Set.univ,Set.univ,Filter.univ_mem (f:=(U : Filter I)),rfl⟩
  have descent {a b c d : B} (hm : Mat (ultraCon η hη U) ψ a b c d) :
      ∃ ρ ∈ S, Mat ρ ψ a b c d := by
    induction hm with
    | row k =>
      obtain ⟨J,hJ,hk⟩ := k
      exact ⟨η J,⟨J,hJ,rfl⟩,.row hk⟩
    | col k =>
      obtain ⟨ρ,hρ⟩ := hne
      exact ⟨ρ,hρ,.col k⟩
    | app o x y z w _ ih =>
      obtain ⟨ρ,hρ,hm⟩ := finite_collect S hdir hne
        (fun i ρ => Mat ρ ψ (x i) (y i) (z i) (w i)) (fun _ _ _ e k => k.mono e) ih
      exact ⟨ρ,hρ,.app o _ _ _ _ hm⟩
  intro a b c d hm
  obtain ⟨_,⟨J,hJ,rfl⟩,m⟩ := descent hm
  exact h J hJ m

/-- A kernel of finite index centralizing the monolith suffices.
There is no need to form the largest such congruence. -/
theorem centralizing_image (hCM : EquationsCongruenceModular E A)
    (hB : ModelsEquations E B) (p : Hom σ B A) (hp : Function.Surjective p.toFun)
    {a b : A} (hsi : ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel a b)
    (η : Set I → Congruence σ B) (hη : ∀ J K, η (J ∪ K) = η J ⊓ η K)
    (U : Ultrafilter I) (hs : ∀ J ∈ U, η J ≤ p.ker ∨
      ∃ ρ : Congruence σ B, ¬ ρ ≤ p.ker ∧ η J ⊓ ρ ≤ p.ker) :
    C (principalCon σ a b)
      (imageCon p hp (ultraCon η hη U ⊔ p.ker) le_sup_right) := by
  let _ := hCM B hB
  let ψ := pull p (principalCon σ a b)
  have hψ (ρ : Congruence σ B) (hn : ¬ ρ ≤ p.ker) : ψ ≤ ρ ⊔ p.ker := by
    let r := ρ ⊔ p.ker
    have hk : p.ker ≤ r := le_sup_right
    let s := imageCon p hp r hk
    have hs' : ∃ x y, x ≠ y ∧ s.Rel x y := by
      by_contra h
      apply hn
      intro x y hxy
      by_contra hn'
      have hr : r.Rel x y := (show ρ ≤ r from le_sup_left) hxy
      exact h ⟨_,_,hn',(imageCon_iff p hp r hk x y).mpr hr⟩
    intro x y h
    exact (imageCon_iff p hp r hk x y).mp (h s (hsi s hs'))
  have step (J : Set I) (hJ : J ∈ U) : CM (η J) ψ p.ker := by
    rcases hs J hJ with hj | ⟨ρ,hn,hmeet⟩
    · exact CM.of_inf_le (inf_le_left.trans hj)
    have h1 : CM ρ (η J) p.ker := CM.of_inf_le (by rw [inf_comm]; exact hmeet)
    exact CM.symm hCM hB (h1.sup_ker.mono (hψ ρ hn))
  apply CM.push p hp
  have eq : pull p (imageCon p hp (ultraCon η hη U ⊔ p.ker) le_sup_right) =
      ultraCon η hη U ⊔ p.ker :=
    Congruence.extensional (imageCon_iff p hp _ le_sup_right)
  rw [eq]
  exact CM.symm hCM hB (CM.ultra η hη U ψ p.ker step).sup_ker

variable {n : ℕ} (G : Fin n → Type u) [∀ i, AlgebraOf σ (G i)] [∀ i, Nonempty (G i)]
    [∀ i, Finite (G i)]

/-- Projection on a set of coordinates of the simultaneous tables. -/
def coordinateCon (f : I → B → ((i : Fin n) → G i))
    (hf : ∀ j, ∀ (o : σ.Op) (x : Fin (σ.arity o) → B) (i : Fin n),
      f j (AlgebraOf.eval o x) i = AlgebraOf.eval o (fun k => f j (x k) i))
    (J : Set I) : Congruence σ B where
  Rel x y := ∀ j ∈ J, f j x = f j y
  refl _ _ _ := rfl
  symm h j hj := (h j hj).symm
  trans h k j hj := (h j hj).trans (k j hj)
  compatible o x y h j hj := by
    funext i
    rw [hf,hf]
    exact congrArg (AlgebraOf.eval (σ:=σ) (A:=G i) o)
      (funext (fun k => congrFun (h k j hj) i))

theorem finite_index_abelian (hg : Generates E G) (hCM : EquationsCongruenceModular E A)
    (rs : RS.{u,v} E) (hA : ModelsEquations E A) (hSI : SI σ A) :
    ∃ γ : Congruence σ A, C γ γ ∧ ∃ z : Fin (Nat.card ((i : Fin n) → G i)) → A,
      ∀ a, ∃ i, γ.Rel a (z i) := by
  classical
  obtain ⟨a,b,hne,hsi⟩ := hSI
  obtain ⟨B,I,inst,p,f,hB,hp,hf,hsep⟩ := present G hg hA ⟨a⟩
  let η := coordinateCon G f hf
  have hη (J K : Set I) : η (J ∪ K) = η J ⊓ η K := by
    apply Congruence.extensional
    intro x y
    exact ⟨fun h => ⟨fun j hj => h j (.inl hj), fun j hj => h j (.inr hj)⟩,
      fun h j hj => hj.elim (h.1 j) (h.2 j)⟩
  have ht : η Set.univ ≤ p.ker := by
    intro x y h
    exact congrArg p.toFun (hsep _ _ fun j => h j (Set.mem_univ _))
  have hz : ¬ η ∅ ≤ p.ker := by
    intro h
    obtain ⟨x,rfl⟩ := hp a
    obtain ⟨y,rfl⟩ := hp b
    exact hne (h (show (η ∅).Rel x y from fun _ hj => hj.elim))
  obtain ⟨U,hU⟩ := filter_split η p.ker hη ht hz
  let θ := ultraCon η hη U ⊔ p.ker
  have hk : p.ker ≤ θ := le_sup_right
  let γ := imageCon p hp θ hk
  have hc : C (principalCon σ a b) γ := centralizing_image hCM hB p hp hsi η hη U hU
  refine ⟨γ,?_,?_⟩
  · by_cases h : ∃ x y, x ≠ y ∧ γ.Rel x y
    · have hle : principalCon σ a b ≤ γ := fun _ _ k => k γ (hsi γ h)
      exact power_C hCM hA rs _ _ hc hle hne (fun _ k => k) hsi
    · intro x y z w hm _
      exact Classical.byContradiction (fun hz => h ⟨z,w,hz,hm.cols.2⟩)
  · apply ultra_reps (fun j x => f j (Function.surjInv hp x)) U γ _ ⟨a⟩
    intro x y h
    have le : ultraCon η hη U ≤ θ := le_sup_left
    exact le (show (ultraCon η hη U).Rel (Function.surjInv hp x) (Function.surjInv hp y)
      from ⟨_,h,fun _ hj => hj⟩)

/-- The finite-size upgrade required from Theorem 10.15. The numerical
estimate is immaterial. We use a common list of term tables and a finite
coloring of each abelian block in place of the matrix ring. -/
theorem freese_mckenzie_10_15_finite_bound (hg : Generates E G)
    (hCM : EquationsCongruenceModular E (PUnit.{u+1})) (rs : RS.{u,v} E) :
    SmallSI.{u,v} E := by
  let m := Nat.card ((i : Fin n) → G i)
  obtain ⟨k,hk⟩ := term_list (σ:=σ) G m
  refine ⟨m * blockBound k,?_⟩
  intro A _ hA hsi
  obtain ⟨γ,hγ,z,hz⟩ := finite_index_abelian (A:=A) G hg hCM rs hA hsi
  obtain ⟨ops,hops⟩ := hk E hg A hA
  exact abelian_block_bound hA hCM hsi γ hγ z hz ops hops

end
end InvariantsUniversality.ResidualDetector.Whole

#print axioms InvariantsUniversality.ResidualDetector.Whole.freese_mckenzie_10_15_finite_bound
