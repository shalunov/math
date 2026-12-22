module
public import SpatialSlices14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Capture14 Trace14
variable {I α : Type} {n p N r : ℕ} {b : Bool} {U : Set (α → ℂ)}

def unpack (v : Option I → ℝ) : I→ℝ := fun i => v (some i)
def timeVal (t : ℝ) := 4*t-2
def attach (t : ℝ) (z : Space p) := Local.put (timeVal t) z
def sliced (F : (I→ℝ)→Set (Space (p+1))) (f : (I→ℝ)→Space (p+1)→Space n) (x : Option I → ℝ) :=
  {z | attach (x none) z ∈ F (unpack x) ∧ inBox (attach (x none) z) ∧ inBox (f (unpack x) (attach (x none) z))}
def output (f : (I→ℝ)→Space (p+1)→Space n) (x : Option I → ℝ) (z : Space p) :=
  f (unpack x) (attach (x none) z)
theorem attach_terms {t : α → ℝ} {z : α→Space p} (ht : T b U t) (hz : V b U z) :
    V b U (fun a => attach (t a) (z a)) := putTerms (sub (Ruled.mul_term (c 4) ht) (c 2)) hz

theorem output_form {f : (I→ℝ)→Space (p+1)→Space n} (hf : enc b f) : enc b (output f) := by
  intro j α U x z y hx hz hy
  exact hf j (fun i => hx (some i)) (attach_terms (hx none) hz) hy
theorem sliced_form {F : (I→ℝ)→Set (Space (p+1))} (hF : Format b F) {f : (I→ℝ)→Space (p+1)→Space n}
    (hf : enc b f) : Format b (sliced F f) := by
  apply format_of
  intro α U x z hx hz
  have ht := attach_terms (hx none) hz
  exact (evalFormat hF (fun i => hx (some i)) ht).conj ((Uniform.box_form ht).conj (vector_box_test hf (fun i => hx (some i)) ht))

/-- Finite plots cover the exact boxed image at interior times. All good
transverse charts are contained in the true target. The parameter family and
active masks have fixed formulas; no joint regularity is assumed here. -/
def Plots {I : Type} (b : Bool) (p n m r : ℕ) (Y : (I→ℝ)→Set (Space n)) :=
  ∃ (L B : ℕ) (g : Fin L → (I→ℝ)→Space (p+1)→Space n) (a : Fin L→(I→ℝ)→ℝ→Prop),
    (∀i, enc b (g i)) ∧ (∀i, Test b (a i)) ∧
    (∀x z, z∈Y x → ∃i t v, unit t ∧ a i x t ∧ cube v ∧ g i x (Local.put t v)=z) ∧
    ∀i x t, unit t → a i x t → (∀v, cube v → g i x (Local.put t v) ∈ Y x) ∧
      (∀v, cube v → ContDiffAt ℝ m (fun w : Space p => g i x (Local.put t w)) v) ∧
      ∀j (d : HP.Index p), (∀k, d k≤r) → ∀v, cube v →
      |SurfaceSigns.mixed (fun w : Space p => g i x (Local.put t w) j) (ManyJet14.letters p d) v| ≤ B

def boxed_image (F : (I→ℝ)→Set (Space (p+1))) (f : (I→ℝ)→Space (p+1)→Space n) (x : I→ℝ) :=
  f x '' {w ∈ F x | inBox w ∧ inBox (f x w)}

theorem from_named_slices [Fintype I] (un : Tameness b) {m r k : ℕ} (hm : m<k) (hr : r<k)
    (old : NamedImages b p n k) {F : (I→ℝ)→Set (Space (p+1))} (hF : Format b F)
    {f : (I→ℝ)→Space (p+1)→Space n} (hf : enc b f) : Plots b p n m r (boxed_image F f) := by
  obtain ⟨L,B,g,a,hg,ha,hit,cert⟩ := sliced_plots un m r k hm hr old (sliced_form hF hf) (output_form hf)
  refine ⟨L,B,g,a,hg,ha,?_,?_⟩
  · rintro x z ⟨w,hw,rfl⟩
    let t := (w 0+2)/4
    have val : timeVal t = w 0 := by dsimp [timeVal,t];ring
    have ht : unit t := by
      obtain ⟨hl,hr⟩ := abs_le.mp (hw.2.1 0)
      dsimp [unit,t];constructor <;> linarith
    have eq : attach t (Fin.tail w) = w := by unfold attach;rw [val];exact Fin.cons_self_tail w
    have good : boxed (sliced F f (Exact14.field x t)) (output f (Exact14.field x t)) :=
      ⟨fun v hv j => hv.2.1 j.succ,fun v hv => hv.2.2⟩
    have inS : Slices (sliced F f) (output f) x t (f x w) := by
      refine ⟨Fin.tail w,?_,?_⟩
      · change attach t (Fin.tail w) ∈ F x ∧ inBox (attach t (Fin.tail w)) ∧ inBox (f x (attach t (Fin.tail w)))
        rwa [eq]
      change f x (attach t (Fin.tail w)) = f x w
      rw [eq]
    obtain ⟨i,hi,v,hv,he⟩ := hit x t (ambient _) good _ inS
    exact ⟨i,t,v,ht,hi,hv,he⟩
  intro i x t _ ht
  obtain ⟨inside,hreg,bounds⟩ := cert i x t ht
  refine ⟨?_,hreg,bounds⟩
  intro v hv
  obtain ⟨u,hu,he⟩ := inside v hv
  exact ⟨attach t u,hu,he⟩
end EAC.ResultI.Count.HP.Uniform.Minor14
end
