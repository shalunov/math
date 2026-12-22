module
public import TropicalComponentCode15
public import CaptureSelector14
public import VectorBest14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Component15
open Geo Trace14 Minor14 SurfaceCount Capture14 ManyCapture14
variable {n p N K : ℕ} {I J α : Type} {U : Set (α→ℂ)} {b : Bool}

theorem group_form (D : Fin N→Bank false p n) (R : Set (Fin K × Fin N))
    {q : α→Slots D K→ℝ} {z : α→Space n} (hq : V false U q) (hz : V false U z) :
    Form false U (fun a=>z a ∈ group D R (q a)) := by
  classical
  apply form_some; intro i; apply form_some; intro j
  by_cases h : (i,j)∈R
  · apply (exV (fun a u=>cube u ∧ (D j).eval (fun s=>q a ⟨i,j,s⟩) u=z a) ?_).congr
      (fun _=>by simp [h])
    refine (ManyCapture14.cube_formula (freshV false U p)).conj ?_
    simp only [funext_iff]
    exact Form.all _ fun l=>(D j).form l (fun s=>old (hq ⟨i,j,s⟩) p)
      (freshV false U p) (old (hz l) p)
  apply (Form.eq (c (b:=false) (U:=U) 0) (c 1)).congr
  intro a;simp [h]

theorem group_format (D : Fin N→Bank false p n) (R : Set (Fin K × Fin N)) :
    Format false (group D R) :=
  group_form D R (fun i=>.var (.inl ⟨_,⟨i,rfl⟩,rfl⟩))
    (fun i=>.var (.inr ⟨_,⟨i,rfl⟩,rfl⟩))

def locallyOpen (X A : Set (Space n)) :=
  ∀z, z∈X → z∈A → ∃r:ℝ, 0<r ∧ ∀y, y∈X → (∀i, dist (y i) (z i)<r) → y∈A

theorem locallyOpen_iff {X A : Set (Space n)} :
    locallyOpen X A ↔ IsOpen ((Subtype.val : X→Space n) ⁻¹' A) := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h z hz
    obtain ⟨r,pos,B⟩:=h z z.2 hz
    refine ⟨r,pos,?_⟩
    intro y hy
    exact B y y.2 ((dist_pi_lt_iff pos).mp hy)
  intro h z hz ha
  obtain ⟨r,pos,B⟩:=h ⟨z,hz⟩ ha
  exact ⟨r,pos,fun y hy near=>B (a:=⟨y,hy⟩) ((dist_pi_lt_iff pos).mpr near)⟩

theorem locallyOpen_form {F : (I→ℝ)→Set (Space n)} {A : (J→ℝ)→Set (Space n)}
    (hf : Format b F) (ha : Format b A) {x : α→I→ℝ} {q : α→J→ℝ}
    (hx : V b U x) (hq : V b U q) :
    Form b U (fun a=>locallyOpen (F (x a)) (A (q a))) := by
  apply all_vec
  let z:=freshV b U n
  apply imp (evalFormat hf (fun i=>old (hx i) n) z)
  apply imp (evalFormat ha (fun i=>old (hq i) n) z)
  apply ex
  refine (lt (c 0) (fresh b _)).conj ?_
  apply all_vec
  let y:=freshV b (extra (extra U n) 1) n
  apply imp (evalFormat hf (fun i=>old (w (old (hx i) n)) n) y)
  apply imp (Form.all _ (fun j=>close (y j) (old (w (z j)) n) (old (fresh b _) n)))
  exact evalFormat ha (fun i=>old (w (old (hq i) n)) n) y

theorem clopen_form {F : (I→ℝ)→Set (Space n)} {A : (J→ℝ)→Set (Space n)}
    (hf : Format b F) (ha : Format b A) {x : α→I→ℝ} {q : α→J→ℝ}
    (hx : V b U x) (hq : V b U q) :
    Form b U (fun a=>IsClopen ((Subtype.val : F (x a) → Space n) ⁻¹' A (q a))) := by
  have hc : Format b (fun q=>(A q)ᶜ) := ha.neg
  apply ((locallyOpen_form hf hc hx hq).conj (locallyOpen_form hf ha hx hq)).congr
  intro a
  rw [locallyOpen_iff,locallyOpen_iff,preimage_compl,isOpen_compl_iff]
  rfl

end EAC.ResultI.Count.HP.Uniform.Component15
end
