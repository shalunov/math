module
public import Atlas13
public import BandJet14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Product14
open Geo
variable {n m s r K L B C : ℕ}

/-- Coordinate assembly may discard, repeat, or permute coordinates. -/
def splice (σ : Fin s → Fin n ⊕ Fin m) (x : Space n) (y : Space m) : Space s :=
  fun j => (σ j).elim x y

def cover (p r K B : ℕ) (X : Set (Space s)) :=
  ∃ g : Fin K → Space p → Space s,
    (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i t, cube t ∧ g i t = z

/-- Two independently charted one-dimensional factors, with no loss in the
jet bound and exactly the product of the input chart counts. -/
theorem product_cover (σ : Fin s → Fin n ⊕ Fin m) {X : Set (Space n)} {Y : Set (Space m)}
    (hX : cover 1 r K B X) (hY : cover 1 r L C Y) {Z : Set (Space s)}
    (hZ : ∀ z ∈ Z, ∃ x ∈ X, ∃ y ∈ Y, splice σ x y = z) :
    cover 2 r (K*L) (max B C) Z := by
  obtain ⟨f,hf,fc⟩ := hX
  obtain ⟨g,hg,gc⟩ := hY
  let e : Fin K × Fin L ≃ Fin (K*L) := finProdFinEquiv
  let F := fun (a : Fin K × Fin L) (u : Space 2) =>
    splice σ (f a.1 (fun _ => u 0)) (g a.2 (fun _ => u 1))
  refine ⟨fun i => F (e.symm i),?_,?_⟩
  · intro i j
    cases h : σ j with
    | inl l => simpa [F,splice,h] using (pull0_jet (hf (e.symm i).1 l)).mono (Nat.le_max_left B C)
    | inr l => simpa [F,splice,h] using (pull1_jet (hg (e.symm i).2 l)).mono (Nat.le_max_right B C)
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := hZ z hz
  obtain ⟨i,t,ht,rfl⟩ := fc x hx
  obtain ⟨j,v,hv,rfl⟩ := gc y hy
  let u : Space 2 := ![t 0,v 0]
  refine ⟨e (i,j),u,?_,?_⟩
  · intro k
    fin_cases k
    · exact ht 0
    · exact hv 0
  have et : (fun _ : Fin 1 => u 0) = t := funext fun a => congrArg t (Subsingleton.elim 0 a)
  have ev : (fun _ : Fin 1 => u 1) = v := funext fun a => congrArg v (Subsingleton.elim 0 a)
  simp only [e.symm_apply_apply,F,et,ev]

def unitInterval := {x : Space 1 | inBox x}

theorem unit_interval_charts (hr : 0 < r) :
    ∃ L C, cover 1 r L C unitInterval := by
  have hF : Family false ({unitInterval} : Set (Set (Space 1))) := by
    refine ⟨Empty,inferInstance,fun _ => unitInterval,?_,fun _ h => ⟨0,(mem_singleton_iff.mp h).symm⟩⟩
    exact box_form (z := Prod.snd) (fun i => .var (.inr ⟨_,⟨i,rfl⟩,rfl⟩))
  obtain ⟨L,C,h⟩ := semialgebraic hr hF (fun X _ => ambient X)
    (fun X hx => (mem_singleton_iff.mp hx) ▸ (fun x hx => hx))
  exact ⟨L,C,h _ (mem_singleton _)⟩

/-- Closed fibers include both endpoints despite the open parameter squares. -/
theorem cylinders {A : Set (Set (Space n))} (hr : 0 < r) (hA : OnBox n r A) :
    ∃ K B, ∀ X ∈ A, ∀ Z : Set (Space (n+1)),
      (∀ z ∈ Z, Fin.tail z ∈ X ∧ |z 0| ≤ 1) → cover 2 r K B Z := by
  obtain ⟨k,b,hk⟩ := hA
  obtain ⟨l,c,hc⟩ := unit_interval_charts hr
  let σ : Fin (n+1) → Fin n ⊕ Fin 1 := Fin.cases (.inr 0) Sum.inl
  refine ⟨k*l,max b c,fun X hx Z hz => product_cover σ (hk X hx) hc ?_⟩
  intro z h
  obtain ⟨ht,hb⟩ := hz z h
  refine ⟨Fin.tail z,ht,(fun _ => z 0),(fun _ => hb),?_⟩
  funext i
  cases i using Fin.cases <;> rfl

theorem semialgebraic_cylinders {A : Set (Set (Space n))} (hr : 0 < r)
    (ha : Family false A) (hd : ∀ X ∈ A, DimLE 1 X) (hb : ∀ X ∈ A, ∀ x ∈ X, inBox x) :
    ∃ K B, ∀ X ∈ A, ∀ Z : Set (Space (n+1)),
      (∀ z ∈ Z, Fin.tail z ∈ X ∧ |z 0| ≤ 1) → cover 2 r K B Z :=
  cylinders hr (semialgebraic hr ha hd hb)

end EAC.ResultI.Count.HP.Uniform.Product14
end
