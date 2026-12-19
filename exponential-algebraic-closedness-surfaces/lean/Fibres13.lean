module
public import Curves13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

variable {F : (I → ℝ) → Set (Space n)} {j i : Fin n}

def Format (b : Bool) (F : (I → ℝ) → Set (Space n)) :=
  Form b (joint (parameters I) (vars n)) (fun z => z.2 ∈ F z.1)

def pair (F : (I → ℝ) → Set (Space n)) (j i : Fin n)
    (x : I → ℝ) (t y : ℝ) := ∃ z ∈ F x, z j = t ∧ z i = y

theorem pair_form (hf : Format b F) (j i : Fin n) : Rel b (pair F j i) := by
  intro α U x t y hx ht hy
  apply exV
  have hz := freshV b U n
  refine Form.conj ?_ ((eq (hz j) (old ht n)).conj (eq (hz i) (old hy n)))
  apply Form.subst_input hf id (fun a : α × Point n => (x a.1,Local.readV a.2))
  rintro _ (⟨_,⟨l,rfl⟩,rfl⟩|⟨_,⟨k,rfl⟩,rfl⟩)
  · exact old (hx l) n
  exact hz k

def thick (F : (I → ℝ) → Set (Space n)) (j : Fin n) (x : I → ℝ) (t : ℝ) :=
  ∃ i, (interior {v | pair F j i x t v}).Nonempty

theorem thick_form (hf : Format b F) (j : Fin n) : Test b (thick F j) := by
  intro α U x t hx ht
  have H (i : Fin n) : Form b U
      (fun a => (interior {v | pair F j i (x a) (t a) v}).Nonempty) := by
    let P := fun (z : Option I → ℝ) y => pair F j i (z ∘ some) (z none) y
    have hp : Test b P := by
      intro β W z s hz hs
      exact pair_form hf j i (x := fun a => z a ∘ some) (fun k => hz (some k)) (hz none) hs
    let z := fun a k => Option.elim k (t a) (x a)
    have hz : V b U z := by
      intro k
      cases k with
      | none => exact ht
      | some k => exact hx k
    exact ex (fun a v => v ∈ interior {s | P (z a) s}) (inside (P := P) hp (wv hz) (fresh b _))
  apply (Form.all (fun a i => ¬ (interior {v | pair F j i (x a) (t a) v}).Nonempty)
    (fun i => (H i).neg)).neg.congr
  exact fun _ => by simp [thick]

def over (F : (I → ℝ) → Set (Space n)) (j i : Fin n) (a d : ℚ)
    (x : I → ℝ) (t : ℝ) := ∀ v ∈ Ioo (a:ℝ) d, pair F j i x t v

theorem over_form (hf : Format b F) (j i : Fin n) (a d : ℚ) :
    Test b (over F j i a d) := by
  intro α U x t hx ht
  apply allR
  exact imp ((lt (c a) (fresh b _)).conj (lt (fresh b _) (c d)))
    (pair_form hf j i (wv hx) (w ht) (fresh b _))

theorem no_rectangle {x : I → ℝ} (hd : DimLE 1 (F x)) {a d : ℚ} (had : (a:ℝ) < d) :
    interior {t | over F j i a d x t} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  by_cases he : i = j
  · subst i
    have hs : Ioo (a:ℝ) d ⊆ {t} := by
      intro v hv
      have h : over F j j a d x t := interior_subset ht
      obtain ⟨z,_,h₁,h₂⟩ := h v hv
      exact h₂.symm.trans h₁
    exact Ioo_infinite had ((finite_singleton t).subset hs)
  let e : Fin 2 ↪ Fin n := ⟨![j,i],by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [he,Ne.symm he]⟩
  let A := interior {t | over F j i a d x t}
  let W := {w : Space 2 | w 0 ∈ A ∧ w 1 ∈ Ioo (a:ℝ) d}
  have ho : IsOpen W := (isOpen_interior.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))
  have hs : W ⊆ (fun z : Space n => z ∘ e) '' F x := by
    intro w hw
    have h : over F j i a d x (w 0) := interior_subset hw.1
    obtain ⟨z,hz,h₁,h₂⟩ := h _ hw.2
    refine ⟨z,hz,?_⟩
    funext k
    fin_cases k
    · exact h₁
    exact h₂
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr had
  have h := interior_maximal hs ho (show ![t,v] ∈ W from ⟨ht,hv⟩)
  rw [hd e] at h
  exact h

theorem thick_empty [Fintype I] (u : Scalar b) (hf : Format b F) {x : I → ℝ}
    (hd : DimLE 1 (F x)) (j : Fin n) : interior {t | thick F j x t} = ∅ := by
  have H : ∀ᶠ t in residual ℝ, ∀ i a d, Split (over F j i a d) x t :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun a =>
      eventually_countable_forall.mpr fun d =>
        typical u (P := over F j i a d) (over_form hf j i a d) x
  by_contra hn
  obtain ⟨t,ht,h⟩ := (dense_of_mem_residual H).inter_open_nonempty _
    isOpen_interior (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨i,hi⟩ := (show thick F j x t from interior_subset (s := {s | thick F j x s}) ht)
  obtain ⟨l,r,hlr,sub⟩ := isOpen_interior.exists_Ioo_subset hi
  obtain ⟨a,d,had,hab⟩ := Local.rat_inside hlr
  have hv : over F j i a d x t := fun _ he => interior_subset (s := {v | pair F j i x t v}) (sub (hab he))
  have ht' := (h i a d).resolve_right fun hn => (interior_subset hn) hv
  rw [no_rectangle hd had] at ht'
  exact ht'

end EAC.ResultI.Count.HP.Uniform
end
