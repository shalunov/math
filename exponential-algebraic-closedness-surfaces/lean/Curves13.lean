module
public import Inverse13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo

variable {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ} {v : Space n} {a d : ℝ}

theorem walk_box (h : Signed v (f x) a d) (hb : ∀ t ∈ Ioo a d, inBox (f x t)) :
    ∀ s, active f (send x v a d) s → inBox (walk f (send x v a d) s) := by
  rintro _ ⟨t,ht,rfl⟩
  rw [show input (send x v a d) = x by rfl, show weights (send x v a d) = v by rfl,at_clock h ht]
  exact hb t ht

theorem walk_lip (h : Signed v (f x) a d) :
    Lip (speed n) (walk f (send x v a d)) (active f (send x v a d)) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩ j
  rw [show input (send x v a d) = x by rfl, show weights (send x v a d) = v by rfl,
    at_clock h ht,at_clock h hs]
  exact dominates h ht hs j

theorem uniform_curves [Fintype I] (u : Scalar b) (hf : Curve b f)
    {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) (r : ℕ) :
    ∃ K, ∀ x, (∀ t, P x t → inBox (f x t)) →
      Pack r (speed n) K (Span (f x) (P x)) := by
  have hA : Test b (active f) := exists_test (R := back f) (back_form hf)
  obtain ⟨L,hL⟩ := lipschitz u (walk_form hf) (P := active f) hA r (speed n)
  obtain ⟨K,hK⟩ := (partition u hf 0).both (cuts u (P := P) hp)
  refine ⟨cost K L,fun x hb => ?_⟩
  obtain ⟨s,hs,he⟩ := hK x
  apply assemble (Q := Clean 0 f x) hb hs he
  intro a d ha _ hd h hP
  obtain ⟨v,hv⟩ := pick h
  have H := fun t ht => hb t (hP t ht)
  apply (hL (send x v a d) (walk_box hv H) (walk_lip hv)).sub le_rfl
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,clock_inside hv ha hd H ht,⟨t,ht,rfl⟩,at_clock hv ht⟩

theorem box_form {z : α → Space n} (hz : V b U z) : Form b U (fun a => inBox (z a)) := by
  apply Form.all
  intro j
  apply ((lt (hz j) (c (-1))).neg.conj (lt (c 1) (hz j)).neg).congr
  exact fun _ => by simp [abs_le]

theorem boxed [Fintype I] (u : Scalar b) (hf : Curve b f) (r : ℕ) :
    ∃ K, ∀ x, Pack r (speed n) K (Span (f x) (fun t => inBox (f x t))) := by
  let P := fun x t => inBox (f x t)
  have hp : Test b P := by
    intro α U x t hx ht
    have e : Form b U (fun a => ∃ z : Space n, (∀ j, f (x a) (t a) j = z j) ∧ inBox z) := by
      apply exV
      have hv := freshV b U n
      refine (Form.all _ (fun j => hf j (x := fun a => x a.1)
        (fun k => old (hx k) n) (old ht n) (hv j))).conj (box_form hv)
    apply e.congr
    intro a
    change _ ↔ inBox (f (x a) (t a))
    exact ⟨fun ⟨z,he,hz⟩ => (funext he).symm ▸ hz, fun h => ⟨_,fun _ => rfl,h⟩⟩
  obtain ⟨K,hK⟩ := uniform_curves u hf (P := P) hp r
  exact ⟨K,fun x => hK x fun _ h => h⟩

end EAC.ResultI.Count.HP.Uniform
end
