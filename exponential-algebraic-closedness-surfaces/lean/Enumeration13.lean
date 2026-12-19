module
public import Fibres13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable [Fintype I] {F : (I → ℝ) → Set (Space n)}

def thinPart (F : (I → ℝ) → Set (Space n)) (j : Fin n) (x : I → ℝ) :=
  {z ∈ F x | inBox z ∧ ¬ thick F j x (z j)}

theorem project (u : Scalar b) (hf : Format b F) (j : Fin n) (r : ℕ) :
    ∃ K, ∀ x, Pack r (speed n) K (thinPart F j x) := by
  classical
  choose K hK using fun i => parameter_bound u (R := pair F j i) (pair_form hf j i)
  have H (i) := ranks (K i) (R := pair F j i) (pair_form hf j i)
  choose g hg he using H
  let J := ∀ i, Fin (K i)
  let f := fun (k : J) (x : I → ℝ) (t : ℝ) (i : Fin n) => g i (k i) x (2*t-1)
  have h (k : J) : Curve b (f k) := by
    intro i α U x t y hx ht hy
    have h₂ : T b U (fun a => 2 * t a) := by
      simpa only [T,Complex.ofReal_mul] using (c (b := b) (U := U) 2).mul ht
    exact hg i (k i) hx (sub h₂ (c 1)) hy
  choose L hL using fun k => boxed u (h k) r
  refine ⟨∑ k, L k,fun x => ?_⟩
  apply Pack.merge (fun k => Span (f k x) (fun t => inBox (f k x t))) L le_rfl (fun k => hL k x)
  rintro z ⟨hz,hb,hn⟩
  have ci (i : Fin n) : ∃ k, g i k x (z j) = z i := by
    apply he
    · exact hK i _ _ (not_nonempty_iff_eq_empty.mp fun h' => hn ⟨i,h'⟩)
    exact ⟨z,hz,rfl,rfl⟩
  choose k hk using ci
  let t := (z j+1)/2
  have ht : t ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb j)
    unfold t
    constructor <;> linarith
  have ht' : f k x t = z := by
    funext i
    unfold f
    rw [show 2*t-1 = z j by unfold t;ring]
    exact hk i
  exact ⟨k,t,ht,by change inBox (f k x t); rw [ht'];exact hb,ht'⟩

def rest (F : (I → ℝ) → Set (Space n)) (x : I → ℝ) :=
  {z : Space n | inBox z ∧ ∀ j, thick F j x (z j)}

theorem grid (u : Scalar b) (hf : Format b F) (r : ℕ) :
    ∃ K, ∀ x, DimLE 1 (F x) → Pack r (speed n) K (rest F x) := by
  classical
  choose K hK using fun j => u (P := thick F j) (thick_form hf j)
  have H (j) := ranks (K j) (b := b) (R := fun x _ y => thick F j x y)
    (fun hx _ hy => thick_form hf j hx hy)
  choose g _ he using H
  let J := ∀ j, Fin (K j)
  refine ⟨Fintype.card J,fun x hd => ?_⟩
  let f := fun (k : J) (j : Fin n) => g j (k j) x 0
  let S := fun k => if inBox (f k) then ({f k} : Set (Space n)) else ∅
  refine Pack.merge S (fun _ => 1) (by simp) (fun k => ?_) ?_
  · unfold S
    split
    · exact one _ ‹_›
    exact vacant
  rintro z ⟨hb,hz⟩
  choose k hk using fun j => he j x 0 (hK j x (thick_empty u hf hd j)) (z j) (hz j)
  have e : f k = z := funext hk
  exact ⟨k,by simp [S,e,hb]⟩

theorem family_pack (u : Scalar b) (hf : Format b F) (r : ℕ) :
    ∃ K, ∀ x, DimLE 1 (F x) → (∀ z ∈ F x, inBox z) → Pack r (speed n) K (F x) := by
  classical
  choose L hL using fun j => project u hf j r
  obtain ⟨M,hM⟩ := grid u hf r
  let sizes := fun i => Option.elim i M L
  refine ⟨∑ i, sizes i,fun x hd hb => ?_⟩
  let S := fun i => Option.elim i (rest F x) (fun j => thinPart F j x)
  refine Pack.merge S sizes le_rfl ?_ ?_
  · intro i
    cases i with
    | none => exact hM x hd
    | some j => exact hL j x
  intro z hz
  by_cases h : ∀ j, thick F j x (z j)
  · exact ⟨none,hb _ hz,h⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact ⟨some j,hz,hb _ hz,hj⟩

end EAC.ResultI.Count.HP.Uniform
end
