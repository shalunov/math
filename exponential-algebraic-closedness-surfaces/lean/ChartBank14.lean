module
public import TraceCurve14
public import RankedBase14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Geo SurfaceCount Exact14

/-- A fixed formula with finitely many real slots. The slot values may
depend on the input member, but its formula may not. -/
structure Bank (b : Bool) (p n : ℕ) where
  Param : Type
  finite : Fintype Param
  eval : (Param → ℝ) → Space p → Space n
  form : ∀ j, SliceGraph b (fun x v => eval x v j)
def Catalogue {p n : ℕ} (b : Bool) (W : Set (Space p → Space n)) :=
  ∃ (N : ℕ) (bank : Fin N → Bank b p n), ∀ g ∈ W, ∃ i q, (bank i).eval q = g

theorem finite_union {p n : ℕ} {b : Bool} {J : Type} [Fintype J]
    (W : J → Set (Space p → Space n)) (h : ∀ j, Catalogue b (W j)) :
    Catalogue b {g | ∃ j, g ∈ W j} := by
  classical
  choose N D hc using h
  let e := Fintype.equivFin (Σ j, Fin (N j))
  refine ⟨_,fun i => D (e.symm i).1 (e.symm i).2,?_⟩
  rintro g ⟨j,hj⟩
  obtain ⟨i,q,he⟩ := hc _ _ hj
  refine ⟨e ⟨j,i⟩,?_⟩
  have H (s : Σ j, Fin (N j)) (hs : s = ⟨j,i⟩) : ∃ v, (D s.1 s.2).eval v = g := by
    subst s; exact ⟨q,he⟩
  exact H _ (e.symm_apply_apply _)

theorem pow_term {b : Bool} {α : Type} {U : Set (α → ℂ)} {f : α → ℝ}
    (h : T b U f) (r : ℕ) : T b U (fun z => f z ^ r) := by
  induction r with
  | zero => simpa using c (b := b) (U := U) 1
  | succ r ih => simpa only [pow_succ] using Ruled.mul_term ih h

theorem lift_terms {b : Bool} {α : Type} {U : Set (α → ℂ)} {v : α → Space 3} {s : α → ℝ}
    (hv : V b U v) (hs : T b U s) : V b U (fun a => liftCell (v a) (s a)) := by
  intro j; fin_cases j
  · exact hv 0
  exact Ruled.add_term (Ruled.mul_term (sub (c 1) hs) (hv 1)) (Ruled.mul_term hs (hv 2))

def rawCharts {I : Type} (F : (I → ℝ) → ℝ → Space 3) (r : ℕ) : Set (Space 2 → Space 2) :=
  {g | ∃ v, Recipe F v ∧ ∀ u : Space 2, g u = liftCell (v ((u 0)^r)) (u 1)}

def constBank (b : Bool) : Bank b 2 2 where
  Param := Fin 3
  finite := inferInstance
  eval := fun x u => liftCell x (u 1)
  form := by intro j α U x u y hx hu hy; exact eq (lift_terms hx (hu 1) j) hy

def affineBank {b : Bool} {I : Type} [Fintype I] (F : (I → ℝ) → ℝ → Space 3)
    (hf : Curve b F) (r : ℕ) : Bank b 2 2 where
  Param := I ⊕ Bool
  finite := inferInstance
  eval := fun x u =>
    liftCell (F (x ∘ Sum.inl) (x (.inr false) + x (.inr true)*(u 0)^r)) (u 1)
  form := by
    intro j α U x z y hx hz hy
    apply Ruled.plug_curve hf (x := fun a => x a ∘ Sum.inl) (fun i => hx (.inl i))
      (Ruled.add_term (hx (.inr false)) (Ruled.mul_term (hx (.inr true)) (pow_term (hz 0) r)))
      (fun a v => liftCell v (z a 1) j = y a)
    exact eq (lift_terms (freshV b U 3) (old (hz 1) 3) j) (old hy 3)

theorem raw_catalogue {b : Bool} {I : Type} [Fintype I] {F : (I → ℝ) → ℝ → Space 3}
    (hf : Curve b F) (r : ℕ) : Catalogue b (rawCharts F r) := by
  let D : Fin 2 → Bank b 2 2 := ![constBank b,affineBank F hf r]
  refine ⟨2,D,?_⟩
  rintro g ⟨v,rv,hv⟩
  rcases rv with ⟨c,he⟩|⟨x,a,d,he⟩
  · refine ⟨0,c,?_⟩
    funext u
    change liftCell c (u 1) = g u
    rw [hv,he]
  let q : I ⊕ Bool → ℝ := Sum.elim x (fun i => if i then d else a)
  refine ⟨1,q,?_⟩
  funext u
  change liftCell (F x (a+d*(u 0)^r)) (u 1) = g u
  rw [hv,he]

def Guard {n : ℕ} (W : Set (Space 2 → Space n)) (r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space 2 → Space n, (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i, g i ∈ W ∧ (∀ u, cube u → g i u ∈ X) ∧ ∃ u, cube u ∧ g i u = z

theorem Guard.increase {n r K B C : ℕ} {X : Set (Space n)} {W}
    (h : Guard W r K B X) (le : B ≤ C) : Guard W r K C X := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,fun i j => (hg i j).mono le,he⟩

theorem strip {b : Bool} {I : Type} [Fintype I] {f : (I → ℝ) → ℝ → Space 3}
    {P : (I → ℝ) → ℝ → Prop} (u : Scalar b) (hf : Curve b f) (hP : Test b P) {r : ℕ} (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, (∀ t, P x t → inBox (f x t)) →
      Guard (rawCharts (walk f) r) r K B (swept (Span (f x) (P x))) := by
  obtain ⟨K,hK⟩ := Trace14.uniform_curves u hf hP r
  obtain ⟨B,hB⟩ := profile_jet hr (speed 3)
  refine ⟨K,2*B,?_⟩
  intro x hb
  obtain ⟨D,hD⟩ := hK x hb
  let c := fun (i : Fin K) (p : Space 1) (j : Fin 3) => (D i).val j 0 ((p 0)^r)
  have hc (i j) : JetBound r B (fun p => c i p j) := hB _ ((D i).property j)
  let g := fun (i : Fin K) (p : Space 2) => liftCell (c i (fun _ => p 0)) (p 1)
  refine ⟨g,?_,?_⟩
  · intro i j; fin_cases j
    · exact (pull0_jet (hc i 0)).mono (by omega)
    exact band_jet (hc i 1) (hc i 2)
  rintro y ⟨z,hz,v,hv,rfl⟩
  obtain ⟨i,t,ht,he,hin,rt⟩ := hD z hz
  refine ⟨i,⟨_,rt,fun _ => rfl⟩,?_,?_⟩
  · intro p hp
    exact ⟨_,hin _ (pow_open hr (hp 0)),p 1,hp 1,rfl⟩
  obtain ⟨s,hs,es⟩ := power_onto hr ht
  let q : Space 2 := ![s,v]
  have hq : cube q := by intro j; fin_cases j <;> first | exact hs | exact hv
  have eqc : c i (fun _ => q 0) = z := by
    funext j
    change (D i).val j 0 (s^r) = z j
    rw [es]; exact he j
  exact ⟨q,hq,by change liftCell (c i (fun _ => q 0)) v = liftCell z v; rw [eqc]⟩
end EAC.ResultI.Count.HP.Uniform.Trace14
end
