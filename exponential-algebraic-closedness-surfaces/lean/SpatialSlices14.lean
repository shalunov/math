module
public import NamedInduction14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Trace14 Kit14 ManyCapture14 Capture14 SurfaceCount Generic14 Tame14
variable {I J α : Type} {p q n K : ℕ} {b : Bool} {U : Set (α → ℂ)}
theorem select_exact [Fintype I] (un : Tameness b) (m r k K B : ℕ) (hm : m<k) (hr : r<k)
    {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel b Z)
    {M : Set (Space p→Space n)} (hM : Catalogue b M) :
    ∃ (N : ℕ) (D : Fin N→Bank b p n) (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ),
    (∀i, MapR b (fun x t => c x t i)) ∧ ∀x t,
      ExactGuard M k K B {z|Z x t z} → Kit14.Covers D K Z (fun j => Tame14.Admissible (D j) m r B Z) x t (c x t) := by
  obtain ⟨N,D,hD⟩ := hM
  obtain ⟨c,hc,H⟩ := select_atlas un.scalar D K hZ (fun j => Tame14.admissible_form (D j) m r B hZ)
  refine ⟨N,D,c,hc,fun x t hg => H x t ?_⟩
  obtain ⟨G,gj,hh⟩ := hg
  refine ⟨G,fun z hz => ?_⟩
  obtain ⟨i,hi,inside,u,hu,eu⟩ := hh z hz
  obtain ⟨j,q,eq⟩ := hD _ hi
  have jets : ∀a,JetBound k B (fun v => (D j).eval q v a) := by rw [eq];exact gj i
  refine ⟨i,j,q,⟨certificate_of_jets _ hm hr jets,?_⟩,eq,u,hu,eu⟩
  rw [eq];exact inside


def Slices (F : (Option I→ℝ)→Set (Space q)) (f : (Option I→ℝ)→Space q→Space n)
    (x : I→ℝ) (t : ℝ) (z : Space n) := z ∈ f (Exact14.field x t) '' F (Exact14.field x t)
theorem slice_rel {F : (Option I→ℝ)→Set (Space q)} (hF : Format b F)
    {f : (Option I→ℝ) → Space q → Space n} (hf : enc b f) : VectorRel b (Slices F f) := by
  intro α U x t z hx ht hz
  have hp : V b U (fun a => Exact14.field (x a) (t a)) := by
    rintro (_|i)
    · exact ht
    exact hx i
  apply (exV (fun (a : α) (v : Space q) => v∈F (Exact14.field (x a) (t a)) ∧
    ∀j, f (Exact14.field (x a) (t a)) v j=z a j) ?_).congr
  · intro a; constructor
    · rintro ⟨v,h,e⟩;exact ⟨v,h,funext e⟩
    rintro ⟨v,h,e⟩;exact ⟨v,h,congrFun e⟩
  refine (evalFormat hF (fun i=>old (hp i) q) (freshV b U q)).conj ?_
  exact Form.all _ (fun j=>hf j (fun i=>old (hp i) q) (freshV b U q) (old (hz j) q))


theorem selected_slices [Fintype I] (un : Tameness b) (m r k : ℕ) (hm : m<k) (hr : r<k)
    (H : NamedImages b p n k) {F : (Option I→ℝ)→Set (Space q)} (hF : Format b F)
    {f : (Option I→ℝ)→Space q→Space n} (hf : enc b f) :
    ∃ (K B N : ℕ) (D : Fin N→Bank b p n) (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ),
    (∀i, MapR b (fun x t => c x t i)) ∧ ∀x t, DimLE p (F (Exact14.field x t)) →
      boxed (F (Exact14.field x t)) (f (Exact14.field x t)) →
      Kit14.Covers D K (Slices F f) (fun j => Tame14.Admissible (D j) m r B (Slices F f)) x t (c x t) := by
  obtain ⟨W,hW,K,B,Q⟩ := H hF hf
  obtain ⟨L,D,c,hc,T⟩ := select_exact un m r k K B hm hr (slice_rel hF hf) hW
  exact ⟨K,B,L,D,c,hc,fun x t hd hb => T x t (Q _ ⟨hd,hb⟩)⟩

def live (D : J→Bank b p n) (m r B : ℕ) (Z : (I→ℝ)→ℝ→Space n→Prop)
    (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ) (v : Fin K × J) (x : I→ℝ) (t : ℝ) :=
  Tame14.Admissible (D v.2) m r B Z x t (Kit14.slot (c x t) v.1 v.2)

theorem live_form [Fintype J] (D : J→Bank b p n) (m r B : ℕ)
    {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel b Z)
    {c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ} (hc : ∀i, MapR b (fun x t=>c x t i)) (v : Fin K × J) :
    Test b (live D m r B Z c v) := by
  intro α U x t hx ht
  classical
  let S := Kit14.Slots D K
  let A := Fintype.card S
  let e := Fintype.equivFin S
  apply plug_slots hc hx ht (fun a q=>Tame14.Admissible (D v.2) m r B Z (x a) (t a) (Kit14.slot q v.1 v.2))
  apply Tame14.admissible_form (D v.2) m r B hZ
  · exact fun i=>old (hx i) A
  · exact old ht A
  exact fun i=>freshV b U A (e ⟨v,i⟩)

theorem sliced_plots [Fintype I] (un : Tameness b) (m r k : ℕ) (hm : m<k) (hr : r<k) (Hn : NamedImages b p n k)
    {F : (Option I→ℝ)→Set (Space q)} (hF : Format b F)
    {f : (Option I→ℝ)→Space q→Space n} (hf : enc b f) :
    ∃ (L B : ℕ) (g : Fin L→ (I→ℝ)→Space (p+1)→Space n) (act : Fin L→(I→ℝ)→ℝ→Prop),
    (∀ i j, SliceGraph b (fun x w=>g i x w j)) ∧ (∀ i, Test b (act i)) ∧
    (∀ x t, DimLE p (F (Exact14.field x t)) → boxed (F (Exact14.field x t)) (f (Exact14.field x t)) → ∀z,Slices F f x t z →
      ∃i,act i x t ∧ ∃u,cube u ∧ g i x (Local.put t u)=z) ∧
    ∀i x t, act i x t →
      (∀u,cube u → Slices F f x t (g i x (Local.put t u))) ∧
      (∀u,cube u → ContDiffAt ℝ m (fun v:Space p=>g i x (Local.put t v)) u) ∧
      (∀j (a:HP.Index p), (∀k,a k≤r) → ∀u,cube u →
        |SurfaceSigns.mixed (fun v:Space p=>g i x (Local.put t v) j) (ManyJet14.letters p a) u|≤B) := by
  classical
  obtain ⟨K,B,N,D,c,hc,H⟩ := selected_slices un m r k hm hr Hn hF hf
  let e := Fintype.equivFin (Fin K × Fin N)
  refine ⟨_,B,fun i=>Kit14.weave D c (e.symm i), fun i=>live D m r B _ c (e.symm i),
    fun i j=>weave_form D hc _ j, fun i=>live_form D m r B (slice_rel hF hf) hc _,?_,?_⟩
  · intro x t hd h z hz
    obtain ⟨i,hi,u,hu,equ⟩ := H x t hd h z hz
    refine ⟨e i,?_,u,hu,?_⟩
    · change live D m r B _ c (e.symm (e i)) x t
      rw [e.symm_apply_apply]; exact hi
    change Kit14.weave D c (e.symm (e i)) x (Local.put t u)=z
    rw [e.symm_apply_apply];exact equ
  intro i x t h
  exact ⟨h.2, Tame14.certificate_smooth _ h.1, fun j a ha u hu=>Tame14.certificate_mixed _ h.1 j ha hu⟩

end EAC.ResultI.Count.HP.Uniform.Minor14
end
