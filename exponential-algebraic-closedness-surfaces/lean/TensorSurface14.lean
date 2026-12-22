module
public import Atlas13
public import BandJet14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform
open Geo

variable {n r : ℕ}

/-- Coordinatewise products of independently chosen points on two curves. -/
def tensorImage (X Y : Set (Space n)) : Set (Space n) :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, (fun j => x j * y j) = z}

/-- Composition of two already charted families. Both bounds precede the
    choice of a member. Subsets need not themselves have a product description. -/
theorem tensor_family {A B S : Set (Set (Space n))} (ha : OnBox n r A) (hb : OnBox n r B)
    (hs : ∀ Z ∈ S, ∃ X ∈ A, ∃ Y ∈ B, Z ⊆ tensorImage X Y) :
    ∃ K C : ℕ, ∀ Z ∈ S, ∃ g : Fin K → Space 2 → Space n,
      (∀ i j, JetBound r C (fun u => g i u j)) ∧
      ∀ z ∈ Z, ∃ i u, cube u ∧ g i u = z := by
  obtain ⟨K,C,hK⟩ := ha
  obtain ⟨L,D,hL⟩ := hb
  let e := Fintype.equivFin (Fin K × Fin L)
  refine ⟨Fintype.card (Fin K × Fin L), C*D, ?_⟩
  intro Z hZ
  obtain ⟨X,hX,Y,hY,sub⟩ := hs Z hZ
  obtain ⟨a,da,ca⟩ := hK X hX
  obtain ⟨b,db,cb⟩ := hL Y hY
  let g := fun (i : Fin (Fintype.card (Fin K × Fin L))) (u : Space 2) (j : Fin n) =>
    a (e.symm i).1 (fun _ => u (0 : Fin 2)) j * b (e.symm i).2 (fun _ => u 1) j
  refine ⟨g, fun i j => tensor_jet (da _ j) (db _ j), ?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := sub hz
  obtain ⟨i,u,hu,rfl⟩ := ca x hx
  obtain ⟨j,v,hv,rfl⟩ := cb y hy
  let w : Space 2 := ![u 0,v 0]
  have hw : cube w := by
    intro k
    fin_cases k
    · exact hu 0
    · exact hv 0
  have hu' : (fun _ : Fin 1 => w 0) = u := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  have hv' : (fun _ : Fin 1 => w 1) = v := by
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  refine ⟨e (i,j),w,hw,?_⟩
  funext l
  simp only [g,e.symm_apply_apply,hu',hv']

/-- Uniform bivariate charts for coordinatewise products of any two boxed
    semialgebraic curve families, or arbitrary sets carried by such products.
    No scalar or chart oracle is assumed. -/
theorem semialgebraic_tensor_surfaces (hr : 0 < r) {A B S : Set (Set (Space n))}
    (ha : Family false A) (da : ∀ X ∈ A, DimLE 1 X) (ba : ∀ X ∈ A, ∀ x ∈ X, inBox x)
    (hb : Family false B) (db : ∀ Y ∈ B, DimLE 1 Y) (bb : ∀ Y ∈ B, ∀ y ∈ Y, inBox y)
    (hs : ∀ Z ∈ S, ∃ X ∈ A, ∃ Y ∈ B, Z ⊆ tensorImage X Y) :
    ∃ K C : ℕ, ∀ Z ∈ S, ∃ g : Fin K → Space 2 → Space n,
      (∀ i j, JetBound r C (fun u => g i u j)) ∧
      ∀ z ∈ Z, ∃ i u, cube u ∧ g i u = z :=
  tensor_family (semialgebraic hr ha da ba) (semialgebraic hr hb db bb) hs

end EAC.ResultI.Count.HP.Uniform
end
