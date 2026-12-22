module
public import PositiveBase14
public import JetMonotone14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Exact14
variable {I α : Type} {b : Bool} {U : Set (α → ℂ)}

theorem form_some {J : Type} [Fintype J] {p : J → α → Prop} (hp : ∀ i, Form b U (p i)) :
    Form b U (fun a => ∃ j, p j a) := ((Form.all _ (fun i => (hp i).neg)).neg).congr fun _ => by simp

/-- Uniform definable choice for a nonempty subset of the bounded interval.
The relation need not be closed, open, or have finite fibers. -/
theorem sample [Fintype I] {R : (I → ℝ) → ℝ → ℝ → Prop} (u : Scalar b) (hR : Rel b R) :
    ∃ f : (I → ℝ) → ℝ → ℝ, MapR b f ∧
      ∀ x t, (∃ y ∈ Icc (-1:ℝ) 1, R x t y) → R x t (f x t) := by
  classical
  let P (d : Option I → ℝ) (v : ℝ) := R (d ∘ some) (d none) v
  have hp : Test b P := by
    intro α U x t hx ht
    exact hR (x := fun a => x a ∘ some) (fun i => hx (some i)) (hx none) ht
  obtain ⟨N,hN⟩ := rim_bound u hp
  obtain ⟨p,hp',num⟩ := ranks N (R := fun d _ v => rim P d v) (fun hd _ ht => rim_test hp hd ht)
  let mid (j : Fin N × Fin N) (x : I → ℝ) (t : ℝ) :=
    (p j.1 (field x t) 0 + p j.2 (field x t) 0)/2
  have hm (j : Fin N × Fin N) : MapR b (mid j) := by
    intro α U x t y hx ht hy
    have hd : V b U (fun a => field (x a) (t a)) := by rintro (_|i);exact ht;exact hx i
    apply plug (hp' j.1) hd (c 0) (fun a v => (v + p j.2 (field (x a) (t a)) 0)/2 = y a)
    apply plug (hp' j.2) (wv hd) (c 0) (fun a v => (Local.readV a.2 0+v)/2 = y a.1)
    apply eq _ (w (w hy))
    apply div _ (c 2)
    simpa only [T,Complex.ofReal_add] using (w (fresh b U)).add (fresh b _)
  let S x t v := R x t v ∧ ∃ j, mid j x t = v
  have hs : Rel b S := by
    intro α U x t y hx ht hy
    exact (hR hx ht hy).conj (form_some (fun j => hm j hx ht hy))
  refine ⟨first S,first_form hs,?_⟩
  intro x t ⟨v,hv,h⟩
  let d := field x t
  have prof : P d v := h
  have hne : {y | S x t y}.Nonempty := by
    rcases rim_or_interval (P := P) (hN d) hv prof with hy|⟨a,z,ha,hz,_,_,hv,he⟩
    · obtain ⟨i,ei⟩ := num d 0 (hN d) v hy
      exact ⟨v,h,⟨(i,i),by change (p i d 0 + p i d 0)/2=v;rw [ei];ring⟩⟩
    obtain ⟨i,ei⟩ := num d 0 (hN d) a ha
    obtain ⟨j,ej⟩ := num d 0 (hN d) z hz
    refine ⟨(a+z)/2,he _ ⟨by linarith [hv.1,hv.2],by linarith [hv.1,hv.2]⟩,(i,j),?_⟩
    change (p i d 0 + p j d 0)/2=_
    rw [ei,ej]
  have hfin : {y | S x t y}.Finite := (finite_range (fun j => mid j x t)).subset (fun _ h => h.2)
  obtain ⟨y,hy⟩ := hfin.isCompact.exists_isLeast hne
  rw [first_least (R := S) hy]
  exact hy.1.1

theorem pair_terms {s t : α → ℝ} (hs : T b U s) (ht : T b U t) :
    V b U (fun a => ![s a,t a]) := by intro j;fin_cases j;exact hs;exact ht

theorem mark_curve {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f)
    {g : (I → ℝ) → ℝ → ℝ} (hg : MapR b g) :
    Curve b (fun x t => ![t,g x t,f x ![t,g x t]]) := by
  intro j α U x t y hx ht hy
  fin_cases j
  · exact eq ht hy
  · exact hg hx ht hy
  apply plug hg hx ht (fun a v => f (x a) ![t a,v] = y a)
  exact hf (wv hx) (pair_terms (w ht) (fresh b _)) (w hy)

theorem active_test {R : (I → ℝ) → ℝ → ℝ → Prop} (hR : Rel b R)
    {g : (I → ℝ) → ℝ → ℝ} (hg : MapR b g) : Test b (fun x t => R x t (g x t)) := by
  intro α U x t hx ht
  exact plug hg hx ht (fun a v => R (x a) (t a) v) (hR (wv hx) (w ht) (fresh b _))

/-- Synchronized curve over EVERY nonempty fiber of a bounded definable relation:
the true horizontal coordinate, a selected fiber point, and the value at that point.
All used charts stay on this marked graph. K,B precede all family parameters. -/
theorem marked_curves [Fintype I] {R : (I → ℝ) → ℝ → ℝ → Prop} {f : (I → ℝ) → Space 2 → ℝ}
    (u : Scalar b) (hR : Rel b R) (hf : SliceGraph b f)
    (hbox : ∀ x t y, R x t y → |t| ≤ 1 ∧ |y| ≤ 1 ∧ |f x ![t,y]| ≤ 1) (r : ℕ) :
    ∃ K B : ℕ, ∀ x, ∃ Q : Fin K → Sheet r B 3,
      ∀ t ∈ Icc (0:ℝ) 1, (∃ y, R x t y) → ∃ i a, a ∈ Ioo (0:ℝ) 1 ∧ (Q i).val 0 0 a = t ∧
        ∀ s ∈ Ioo (0:ℝ) 1, let z := fun j => (Q i).val j 0 s
          R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2 := by
  obtain ⟨g,hg,sel⟩ := sample u hR
  let G (x : I → ℝ) (t : ℝ) : Space 3 := ![t,g x t,f x ![t,g x t]]
  let P (x : I → ℝ) (t : ℝ) := R x t (g x t)
  obtain ⟨K,H⟩ := Exact14.uniform_curves (f := G) (P := P) u (mark_curve hf hg) (active_test hR hg) r
  refine ⟨K,speed 3,fun x => ?_⟩
  obtain ⟨Q,hQ⟩ := H x (fun t ht j => by
    obtain ⟨h0,h1,h2⟩ := hbox x t _ ht
    fin_cases j;exact h0;exact h1;exact h2)
  refine ⟨Q,fun t ht ⟨y,hy⟩ => ?_⟩
  have hv : P x t := sel x t ⟨y,abs_le.mp (hbox x t y hy).2.1,hy⟩
  obtain ⟨i,a,ha,he,hi⟩ := hQ (G x t) ⟨t,ht,hv,rfl⟩
  refine ⟨i,a,ha,he 0,fun s hs => ?_⟩
  obtain ⟨w,_,hw,eqw⟩ := hi s hs
  change (fun z : Space 3 => R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2) (fun j => (Q i).val j 0 s)
  rw [← eqw]
  exact ⟨hw,rfl⟩
end EAC.ResultI.Count.HP.Uniform.Capture14
end
