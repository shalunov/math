module
public import ReverseFormula14
@[expose] public section
noncomputable section
open Set Filter Function FirstOrder FirstOrder.Language Hyperreal
namespace EAC.ResultI.Count.HP.Local.Real14

theorem real_interval {S : Set ℝ} (h : interior S≠∅) :
    ∃ l u, l<u ∧ Ioo l u ⊆ S := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨l,u,hx,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨l,u,hx.1.trans hx.2,inc⟩

theorem nonstandard_of_unary (H : Unary) : NonstandardUnary := by
  classical
  intro m φ a
  choose b hb using fun i => ofSeq_surjective (a i)
  let x : ℕ→Space m := fun n i => b i n
  have ea : a=fun i => ofSeq (fun n => x n i) := (funext hb).symm
  rw [ea]
  let P := fun (x : Space m) (t : ℝ) => φ.Realize (Option.elim' t x)
  have hp : DP (fun v : Option (Fin m)→ℝ => P (v∘some) (v none)) := by
    refine ⟨φ,?_⟩
    ext v
    have e : Option.elim' (v none) (v∘some)=v := by funext j;cases j <;> rfl
    simp [P,e]
  let S : Set Hyperreal := {t | φ.Realize (Option.elim' t (fun i => ofSeq (fun n => x n i)))}
  let U := fun n => {t | P (x n) t}
  change S.Finite ∨ ∃l u,l<u ∧ Ioo l u ⊆ S
  by_cases h : ∀ᶠ n in hyperfilter ℕ, interior (U n)=∅
  · left
    obtain ⟨K,hK⟩ := H (real_binary hp)
    by_contra hS
    let g := Set.Infinite.natEmbedding S hS
    let hpt : Fin (K+1)→Hyperreal := fun j => (g (j:ℕ)).1
    have hinj : Injective hpt := fun i j e => Fin.ext (g.injective (Subtype.ext e))
    choose s hs using fun j => ofSeq_surjective (hpt j)
    have good : ∀ᶠ n in hyperfilter ℕ,∀j,P (x n) (s j n) := by
      apply eventually_all.mpr
      intro j
      apply (scalar_los φ x (s j)).mp
      rw [hs j]
      exact (g (j:ℕ)).2
    have hi : ∀ᶠ n in hyperfilter ℕ,Injective (fun j => s j n) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases e : i=j
      · exact Eventually.of_forall fun _ _ => e
      have hn : ¬(∀ᶠ n in hyperfilter ℕ, s i n=s j n) := fun he =>
        e (hinj ((hs i).symm.trans ((Quotient.sound he).trans (hs j))))
      exact ((hyperfilter ℕ).eventually_not.mpr hn).mono fun _ ne eq => (ne eq).elim
    obtain ⟨n,hn,hg,hi⟩ := (h.and (good.and hi)).exists
    have lim := hK (x n) hn (Finset.univ.image (fun j => s j n)) (by
      intro z hz;rcases Finset.mem_image.mp hz with ⟨j,_,rfl⟩;exact hg j)
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at lim
    omega
  · right
    let l := fun n => if hn : interior (U n)≠∅ then (real_interval hn).choose else 0
    let u := fun n => if hn : interior (U n)≠∅ then (real_interval hn).choose_spec.choose else 0
    have hu : ∀ᶠ n in hyperfilter ℕ, l n<u n ∧ Ioo (l n) (u n) ⊆ U n := by
      filter_upwards [(hyperfilter ℕ).eventually_not.mpr h] with n hn
      simpa only [l,u,dif_pos hn] using (real_interval hn).choose_spec.choose_spec
    refine ⟨ofSeq l,ofSeq u,ofSeq_lt_ofSeq.mpr (hu.mono fun _ hn => hn.1),?_⟩
    rintro z ⟨hl,hr⟩
    obtain ⟨z,rfl⟩ := ofSeq_surjective z
    apply (scalar_los φ x z).mpr
    filter_upwards [hu,ofSeq_lt_ofSeq.mp hl,ofSeq_lt_ofSeq.mp hr] with n hn h1 h2
    exact hn.2 ⟨h1,h2⟩

/-- Exactly the hard scalar input, in a single ultrapower; neither a prior
uniform estimate nor a higher-dimensional cell-decomposition theorem. -/
theorem unary_iff_nonstandard : Unary ↔ NonstandardUnary :=
  ⟨nonstandard_of_unary,unary_of_nonstandard⟩
end EAC.ResultI.Count.HP.Local.Real14
end
