module
public import Cuts13
public import Mathlib.Analysis.Calculus.Monotone
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

variable {F : (I → ℝ) → ℝ → ℝ}

def rises (f : ℝ → ℝ) (q : ℚ) (d : Bool) (s : ℝ) :=
  s < q ∧ ∀ t ∈ Ioo s (q:ℝ), (f t < f s ↔ d = true)

theorem rise_test (h : MapR b F) (q : ℚ) (d : Bool) : Test b (fun x => rises (F x) q d) := by
  intro α U x t hx ht
  refine (lt ht (c q)).conj ?_
  apply allR
  refine imp ((lt (w ht) (fresh b _)).conj (lt (fresh b _) (c q))) ?_
  have he : Form b (extra U 1)
      (fun a => F (x a.1) (Local.readV a.2 0) < F (x a.1) (t a.1)) := by
    apply plug h (wv hx) (fresh b _) (fun a z => z < F (x a.1) (t a.1))
    exact plug h (wv (wv hx)) (w (w ht)) (fun a z => Local.readV a.2 0 < z)
      (lt (w (fresh b _)) (fresh b _))
  cases d
  · exact he.neg.congr fun _ => by simp
  exact he.congr fun _ => by simp

theorem direction [Fintype I] (u : Scalar b) (h : MapR b F) (x : I → ℝ) (s : ℝ) :
    ∃ q d, rises (F x) q d s := by
  let P := fun (y : I → ℝ) t => F y t < F y s
  have hp : Test b P := by
    intro α U y t hy ht
    apply plug h hy ht (fun a z => z < F (y a) s)
    exact plug h (wv hy) (c s) (fun a z => Local.readV a.2 0 < z) (lt (w (fresh b _)) (fresh b _))
  obtain ⟨q,hq,hh|hh⟩ := right u (P := P) hp x s
  · exact ⟨q,true,hq,fun _ ht => iff_of_true (hh _ ht) rfl⟩
  exact ⟨q,false,hq,fun _ ht => iff_of_false (hh _ ht) (by decide)⟩

theorem subinterval [Fintype I] (u : Scalar b) (h : MapR b F) (x : I → ℝ)
    (O : Set ℝ) (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ l d, l < d ∧ Ioo l d ⊆ O ∧
      (MonotoneOn (F x) (Ioo l d) ∨ MonotoneOn (-F x) (Ioo l d)) := by
  have H : ∀ᶠ t in residual ℝ, ∀ q : ℚ, ∀ i : Bool,
      Split (fun x => rises (F x) q i) x t :=
    eventually_countable_forall.mpr fun q => eventually_countable_forall.mpr fun i =>
      typical u (P := fun x => rises (F x) q i) (rise_test h q i) x
  obtain ⟨t,ht,he⟩ := (dense_of_mem_residual H).inter_open_nonempty O ho hne
  obtain ⟨q,i,hq⟩ := direction u h x t
  have hi : t ∈ interior {s | rises (F x) q i s} :=
    (he q i).resolve_right fun hn => (interior_subset hn) hq
  obtain ⟨l,d,hd,hsub⟩ := (ho.inter isOpen_interior).exists_Ioo_subset
    (show (O ∩ interior {s | rises (F x) q i s}).Nonempty from ⟨t,ht,hi⟩)
  have hh (s) (hs : s ∈ Ioo l d) : rises (F x) q i s := interior_subset (s := {v | rises (F x) q i v}) (hsub hs).2
  refine ⟨l,d,hd,fun _ hs => (hsub hs).1,?_⟩
  cases i
  · left
    intro a ha c hc hac
    rcases hac.eq_or_lt with rfl|h'
    · exact le_rfl
    exact le_of_not_gt fun hn => Bool.false_ne_true (((hh _ ha).2 _ ⟨h',(hh _ hc).1⟩).mp hn)
  right
  intro a ha c hc hac
  rcases hac.eq_or_lt with rfl|h'
  · exact le_rfl
  exact neg_le_neg (((hh _ ha).2 _ ⟨h',(hh _ hc).1⟩).mpr rfl).le

theorem regular [Fintype I] (u : Scalar b) (h : MapR b F) :
    Away (fun x t => DifferentiableAt ℝ (F x) t) := by
  have empty (x : I → ℝ) : interior {t | ¬DifferentiableAt ℝ (F x) t} = ∅ := by
    by_contra hn
    obtain ⟨l,d,hd,hsub,hm⟩ := subinterval u h x _ isOpen_interior (nonempty_iff_ne_empty.mpr hn)
    have exd {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo l d)) :
        ∃ t ∈ Ioo l d, DifferentiableAt ℝ f t := by
      obtain ⟨t,ht,he⟩ := (MeasureTheory.Measure.dense_of_ae
        hf.ae_differentiableWithinAt_of_mem).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hd)
      exact ⟨t,ht,(he ht).differentiableAt (isOpen_Ioo.mem_nhds ht)⟩
    rcases hm with hm|hm
    · obtain ⟨t,ht,he⟩ := exd hm
      exact (interior_subset (hsub ht)) he
    obtain ⟨t,ht,he⟩ := exd hm
    exact (interior_subset (hsub ht)) (by simpa using he.neg)
  obtain ⟨K,hK⟩ := small u (P := fun x t => ¬DifferentiableAt ℝ (F x) t)
    (fun hx ht => (h.smooth hx ht).neg) empty
  exact ⟨K,fun x => by simpa using hK x⟩

end EAC.ResultI.Count.HP.Uniform
end
