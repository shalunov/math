module
public import Partition13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable {a d v o : ℝ} {B : ℕ} {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ}

def Lip (B : ℕ) (g : ℝ → Space n) (P : ℝ → Prop) :=
  ∀ t, P t → ∀ s, P s → ∀ j, |g s j - g t j| ≤ B * |s - t|

theorem change_var {g : ℝ → ℝ} {c : ℝ}
    (hm : MonotoneOn g (Ioo a d) ∨ AntitoneOn g (Ioo a d))
    (hi : MapsTo (fun t => o + v*t) (Ioo (0:ℝ) 2) (Ioo a d)) :
    MonotoneOn (fun t => g (o+v*t)*c) (Ioo (0:ℝ) 2) ∨
    AntitoneOn (fun t => g (o+v*t)*c) (Ioo (0:ℝ) 2) := by
  have hh : MonotoneOn (fun t => g (o+v*t)) (Ioo (0:ℝ) 2) ∨
      AntitoneOn (fun t => g (o+v*t)) (Ioo (0:ℝ) 2) := by
    rcases le_total 0 v with h|h
    · have he {s t : ℝ} (hst : s ≤ t) := add_le_add_right (mul_le_mul_of_nonneg_left hst h) o
      rcases hm with hm|hm
      · exact .inl fun _ hs _ ht hst => hm (hi hs) (hi ht) (he hst)
      exact .inr fun _ hs _ ht hst => hm (hi hs) (hi ht) (he hst)
    have he {s t : ℝ} (hst : s ≤ t) := add_le_add_right (mul_le_mul_of_nonpos_left hst h) o
    rcases hm with hm|hm
    · exact .inr fun _ hs _ ht hst => hm (hi ht) (hi hs) (he hst)
    exact .inl fun _ hs _ ht hst => hm (hi ht) (hi hs) (he hst)
  rcases le_total 0 c with hc|hc <;> rcases hh with hg|hg
  · exact .inl fun _ hs _ ht hst => mul_le_mul_of_nonneg_right (hg hs ht hst) hc
  · exact .inr fun _ hs _ ht hst => mul_le_mul_of_nonneg_right (hg hs ht hst) hc
  · exact .inr fun _ hs _ ht hst => mul_le_mul_of_nonpos_right (hg hs ht hst) hc
  exact .inl fun _ hs _ ht hst => mul_le_mul_of_nonpos_right (hg hs ht hst) hc

def affine (g : ℝ → Space n) (o v : ℝ) (j : Fin n) (k : ℕ) (t : ℝ) :=
  jet (fun z => g z j) k (o + v*t) * v^k

theorem affine_profile (h : ∀ t ∈ Ioo a d, Clean r f x t)
    (hb : ∀ t ∈ Ioo a d, inBox (f x t)) (hl : Lip B (f x) (fun z => z ∈ Ioo a d))
    (hv : |v| ≤ 1) (hi : MapsTo (fun t => o + v*t) (Ioo (0:ℝ) 2) (Ioo a d))
    (j : Fin n) : Profile r B (affine (f x) o v j) := by
  constructor
  · intro t ht
    simpa [affine,jet] using hb _ (hi ⟨ht.1,ht.2.trans (by norm_num)⟩) j
  · intro t ht
    have hz : o + v*t ∈ Ioo a d := hi ht
    have hd : DifferentiableAt ℝ (fun z => f x z j) (o+v*t) := (h _ hz j ⟨0,by omega⟩).1
    have H := hd.hasDerivAt.le_of_lip' (Nat.cast_nonneg B) (by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with z hZ
      simpa only [Real.norm_eq_abs] using hl _ hz _ hZ j)
    rw [Real.norm_eq_abs] at H
    rw [affine,jet,jet,pow_one,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans H
  · intro k hk t ht
    have hd := (h _ (hi ht) j ⟨k,by omega⟩).1.hasDerivAt
    have ha : HasDerivAt (fun z => o + v*z) v t := by
      simpa using ((hasDerivAt_id' t).const_mul v).const_add o
    have H := (hd.comp t ha).mul_const (v^k)
    simp only [affine,jet,pow_succ',← mul_assoc]
    exact H
  intro k _ hk
  exact change_var (jet_mono h j k hk) hi

end EAC.ResultI.Count.HP.Uniform
end
