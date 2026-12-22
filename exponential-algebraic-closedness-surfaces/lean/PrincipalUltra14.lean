module
public import PrincipalUnary14
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Analysis.Real.Hyperreal
@[expose] public section
noncomputable section
open Set Filter Function FirstOrder FirstOrder.Language Hyperreal
namespace EAC.ResultI.Count.HP.Local.Real14

abbrev parLang := lang.withConstants (↥(Set.univ : Set ℝ))
abbrev UP := (hyperfilter ℕ : Filter ℕ).Product (fun _ => ℝ)
instance hStructure : parLang.Structure Hyperreal := Ultraproduct.«structure» (M := fun _ : ℕ => ℝ) (u := hyperfilter ℕ)

def NonstandardUnary : Prop := ∀ (m : ℕ) (φ : parLang.Formula (Option (Fin m))) (a : Fin m→Hyperreal),
  let S : Set Hyperreal := {t | φ.Realize (Option.elim' t a)}
  S.Finite ∨ ∃ l u : Hyperreal, l<u ∧ Ioo l u ⊆ S

/-- Transfer the one actual formula, including its real named parameters. -/
theorem scalar_los {m : ℕ} (φ : parLang.Formula (Option (Fin m)))
    (a : ℕ→Space m) (t : ℕ→ℝ) :
    φ.Realize (Option.elim' (ofSeq t) (fun i => ofSeq (fun n => a n i))) ↔
      ∀ᶠ n in hyperfilter ℕ, φ.Realize (Option.elim' (t n) (a n)) := by
  let v := fun i : Option (Fin m) => Option.elim' t (fun j n => a n j) i
  have H := Ultraproduct.realize_formula_cast (M := fun _ : ℕ => ℝ) (u := hyperfilter ℕ) φ v
  have e (n) : (fun i => v i n) = Option.elim' (t n) (a n) := by funext i;cases i <;> rfl
  rw [show Option.elim' (ofSeq t) (fun i => ofSeq (fun n => a n i)) = (fun i => ofSeq (v i)) by
    funext i;cases i <;> rfl]
  simp only [e] at H; exact H

theorem gap_witness {S : Set ℝ} (he : interior S=∅) {a b : ℝ} (h : a<b) :
    ∃t∈Ioo a b,t∉S := by
  obtain ⟨c,hc⟩ := exists_between h
  by_contra! hn
  have h' := interior_maximal (show Ioo a b⊆S from hn) isOpen_Ioo hc
  rw [he] at h'
  exact h'

/-- A single definable family with no uniform finite bound gives a single
hyperreal fiber with infinitely many distinct points and no interval. -/
theorem unary_of_nonstandard (tam : NonstandardUnary) : Unary := by
  classical
  intro m P hp
  obtain ⟨φ,hφ⟩ := binary_real hp
  have eq (x : Space m) (t : ℝ) : P x t ↔ φ.Realize (Option.elim' t x) := by
    exact Set.ext_iff.mp hφ (Option.elim' t x)
  by_contra! bad
  have huge (n : ℕ) : ∃x : Space m, interior {t | P x t}=∅ ∧
      ∃s : Finset ℝ, (∀t ∈ s,P x t) ∧ n<s.card := by
    obtain ⟨x,hx,hn⟩ := bad n
    unfold Size at hn
    push_neg at hn
    exact ⟨x,hx,hn⟩
  choose a ha s hs hbig using huge
  let sample := fun j n : ℕ => if h : j<(s n).card then
    (s n).orderEmbOfFin rfl ⟨j,h⟩ else 0
  have hmem {j n : ℕ} (h : j≤n) : sample j n ∈ s n := by
    have h' := h.trans_lt (hbig n)
    simp only [sample,dif_pos h'];exact (s n).orderEmbOfFin_mem _ _
  let S : Set Hyperreal := {t | φ.Realize (Option.elim' t (fun i => ofSeq (fun n => a n i)))}
  let F := fun j => ofSeq (sample j)
  have sub : range F ⊆ S := by
    rintro _ ⟨j,rfl⟩
    apply (scalar_los φ a (sample j)).mpr
    filter_upwards [(eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop] with n hn
    exact (eq _ _).mp (hs n _ (hmem hn))
  have inj : Function.Injective F := by
    intro i j hij
    have e : ∀ᶠ n in hyperfilter ℕ, sample i n=sample j n := Quotient.exact hij
    have h := e.and ((eventually_ge_atTop (max i j)).filter_mono Nat.hyperfilter_le_atTop)
    obtain ⟨n,hn,hm⟩ := h.exists
    have hi := ((Nat.le_max_left i j).trans hm).trans_lt (hbig n)
    have hj := ((Nat.le_max_right i j).trans hm).trans_lt (hbig n)
    simp only [sample,dif_pos hi,dif_pos hj] at hn
    exact congrArg Fin.val (((s n).orderEmbOfFin rfl).injective hn)
  rcases tam m φ (fun i => ofSeq (fun n => a n i)) with hS|⟨l,u,hlu,hinc⟩
  · exact (Set.infinite_range_of_injective inj) (hS.subset sub)
  obtain ⟨l,rfl⟩ := ofSeq_surjective l
  obtain ⟨u,rfl⟩ := ofSeq_surjective u
  have Hlu := ofSeq_lt_ofSeq.mp hlu
  let w := fun n => if h : l n < u n then (gap_witness (ha n) h).choose else 0
  have hw : ∀ᶠ n in hyperfilter ℕ, w n ∈ Ioo (l n) (u n) ∧ ¬P (a n) (w n) := by
    filter_upwards [Hlu] with n hn
    simpa only [w,dif_pos hn,Set.mem_setOf_eq] using (gap_witness (ha n) hn).choose_spec
  have hits := hinc (a := ofSeq w) ⟨ofSeq_lt_ofSeq.mpr (hw.mono fun _ h => h.1.1),
    ofSeq_lt_ofSeq.mpr (hw.mono fun _ h => h.1.2)⟩
  have T := (scalar_los φ a w).mp hits
  obtain ⟨n,hn,hp'⟩ := (hw.and T).exists
  exact hn.2 ((eq _ _).mpr hp')

end EAC.ResultI.Count.HP.Local.Real14
end
