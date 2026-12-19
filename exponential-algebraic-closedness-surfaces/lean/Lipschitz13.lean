module
public import Packets13
public import Affine13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable {B : ℕ} {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ}

theorem halves {a d : ℝ} (ha : 0 ≤ a) (had : a < d) (hd : d ≤ 1)
    (h : ∀ t ∈ Ioo a d, Clean r f x t)
    (hb : ∀ t ∈ Ioo a d, inBox (f x t)) (hl : Lip B (f x) (fun z => z ∈ Ioo a d)) :
    Pack r B 3 (f x '' Ioo a d) := by
  let v := (d-a)/2
  have hv : 0 < v := by unfold v; linarith
  have hv' : |v| ≤ 1 := by rw [abs_of_pos hv]; unfold v; linarith
  have hL : MapsTo (fun t => a + v*t) (Ioo (0:ℝ) 2) (Ioo a d) := by
    intro t ht
    change a + v*t ∈ Ioo a d
    have e := mul_lt_mul_of_pos_left ht.2 hv
    have e' := mul_pos hv ht.1
    constructor <;> unfold v at * <;> linarith
  have hR : MapsTo (fun t => d + -v*t) (Ioo (0:ℝ) 2) (Ioo a d) := by
    intro t ht
    change d + -v*t ∈ Ioo a d
    have e := mul_lt_mul_of_pos_left ht.2 hv
    have e' := mul_pos hv ht.1
    constructor <;> unfold v at * <;> linarith
  let L : Sheet r B n := ⟨_,affine_profile h hb hl hv' hL⟩
  let R : Sheet r B n := ⟨_,affine_profile h hb hl (by rwa [abs_neg]) hR⟩
  let M := constant r B (f x (a+v)) (hb _ (by constructor <;> unfold v <;> linarith))
  refine ⟨![L,R,M],?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases lt_trichotomy t (a+v) with ht'|rfl|ht'
  · have he : a + v*((t-a)/v) = t := by field_simp;ring
    refine ⟨0,(t-a)/v,⟨div_pos (sub_pos.mpr ht.1) hv,(div_lt_one hv).mpr (by linarith)⟩,fun j => ?_⟩
    change affine (f x) a v j 0 _ = _
    simp only [affine,jet,he,pow_zero,mul_one]
  · exact ⟨2,1/2,by norm_num,fun _ => rfl⟩
  have he : d + -v*((d-t)/v) = t := by field_simp;ring
  refine ⟨1,(d-t)/v,⟨div_pos (sub_pos.mpr ht.2) hv,(div_lt_one hv).mpr (by unfold v at *; linarith)⟩,
    fun j => ?_⟩
  change affine (f x) d (-v) j 0 _ = _
  simp only [affine,jet,he,pow_zero,mul_one]

theorem lipschitz [Fintype I] (u : Scalar b) (hf : Curve b f)
    {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) (r B : ℕ) :
    ∃ K, ∀ x, (∀ t, P x t → inBox (f x t)) → Lip B (f x) (P x) →
      Pack r B K (Span (f x) (P x)) := by
  obtain ⟨K,hK⟩ := (partition u hf r).both (cuts u (P := P) hp)
  refine ⟨cost K 3,fun x hb hl => ?_⟩
  obtain ⟨s,hs,he⟩ := hK x
  exact assemble (Q := Clean r f x) hb hs he fun a d ha had hd h hP =>
    halves ha had hd h (fun t ht => hb t (hP t ht))
      (fun t ht z hz => hl t (hP _ ht) z (hP _ hz))

end EAC.ResultI.Count.HP.Uniform
end
