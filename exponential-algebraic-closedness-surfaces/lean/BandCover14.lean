module
public import Dilations13
public import BandJet14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform
open Geo
namespace Ruled

def slot {m : ℕ} (z : Space m) (q : Option (Fin m)) : ℝ := q.elim 0 z

private theorem slot_jet {r B m : ℕ} {c : Space 1 → Space m}
    (hc : ∀ j, JetBound r B (fun s => c s j)) (q : Option (Fin m)) :
    JetBound r B (fun s => slot (c s) q) := by
  cases q with
  | some j => exact hc j
  | none =>
    refine ⟨by simp [slot],fun _ _ => 0,?_,rfl,by simp⟩
    intro a ha x y hx hy t ht
    simpa using hasDerivAt_const t (0:ℝ)

/-- The two choices of endpoint are coordinates of the *same* point on a curve.
The coefficients of its defining family need not be bounded. -/
def segments {n m : ℕ} (lo hi : Fin n → Option (Fin m)) (Y : Set (Space m)) : Set (Space n) :=
  {x | ∃ z ∈ Y, ∃ t ∈ Icc (0 : ℝ) 1,
    ∀ j, (1-t)*slot z (lo j) + t*slot z (hi j) = x j}

private def leftSlot {α : Type} (s : Option Bool) (a b : α) :=
  if s = some true then b else a

private def rightSlot {α : Type} (s : Option Bool) (a b : α) :=
  if s = some false then a else b

/-- The middle chart uses a genuinely positive parameter. Two degenerate
charts cover its otherwise missing endpoints from the *open* square. -/
private theorem weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s : Option Bool, ∃ v ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ,
      (1 - v) * leftSlot s a b + v * rightSlot s a b = (1-t)*a+t*b := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    refine ⟨some false, 1/2, by norm_num, ?_⟩
    intro a b
    simp [leftSlot,rightSlot]; ring
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    refine ⟨some true, 1/2, by norm_num, ?_⟩
    intro a b
    simp [leftSlot,rightSlot]; ring
  exact ⟨none,t,⟨h,h'⟩,by simp [leftSlot,rightSlot]⟩

/-- Quantifier order is the same as in `Geo.UnitCharts`: one count and
one jet bound for *all* input sets, without choosing unrelated charts
for the two boundary curves. Extra restrictions on the sets being
covered cost no charts. -/
theorem of_curve_atlas {m n r : ℕ} {E : Set (Set (Space m))}
    {A : Set (Set (Space n))} (lo hi : Fin n → Option (Fin m))
    (hE : OnBox m r E) (hA : ∀ X ∈ A, ∃ Y ∈ E, X ⊆ segments lo hi Y) :
    ∃ K B : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space 2 → Space n,
      (∀ i j, JetBound r B (fun u => g i u j)) ∧
      ∀ x ∈ X, ∃ i u, cube u ∧ g i u = x := by
  classical
  obtain ⟨K,B,hK⟩ := hE
  let J := Fin K × Option Bool
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,2*B,?_⟩
  intro X hx
  obtain ⟨Y,hy,hs⟩ := hA X hx
  obtain ⟨c,hc,cov⟩ := hK Y hy
  let f : J → Space 2 → Space n := fun q u j =>
    (1-u 1)*slot (c q.1 (fun _ => u 0)) (leftSlot q.2 (lo j) (hi j)) +
    u 1*slot (c q.1 (fun _ => u 0)) (rightSlot q.2 (lo j) (hi j))
  refine ⟨fun l => f (e.symm l),?_,?_⟩
  · intro l j
    exact band_jet (slot_jet (hc (e.symm l).1) _) (slot_jet (hc (e.symm l).1) _)
  intro x hX
  obtain ⟨z,hz,t,ht,he⟩ := hs hX
  obtain ⟨i,u,hu,ez⟩ := cov z hz
  obtain ⟨s,v,hv,ev⟩ := weights ht
  let y : Space 2 := Fin.cons (u 0) (fun _ : Fin 1 => v)
  have hyc : cube y := fun j => Fin.cases (hu 0) (fun _ => hv) j
  have ey : (fun _ : Fin 1 => y 0) = u :=
    funext (fun k => congrArg u (Subsingleton.elim 0 k))
  refine ⟨e (i,s),y,hyc,?_⟩
  change f (e.symm (e (i,s))) y = x
  rw [e.symm_apply_apply]
  funext j
  simp only [f,ey,ez]
  change (1-v)*slot z (leftSlot s (lo j) (hi j)) + v*slot z (rightSlot s (lo j) (hi j)) = x j
  have hleft : slot z (leftSlot s (lo j) (hi j)) = leftSlot s (slot z (lo j)) (slot z (hi j)) := by
    by_cases h : s = some true <;> simp [leftSlot,h]
  have hright : slot z (rightSlot s (lo j) (hi j)) = rightSlot s (slot z (lo j)) (slot z (hi j)) := by
    by_cases h : s = some false <;> simp [rightSlot,h]
  rw [hleft,hright,ev]
  exact he j

/-- No analytic atlas is an input to this theorem: Pass 13 constructs
the common endpoint charts from the bounded semialgebraic family itself. -/
theorem semialgebraic_segments {m n r : ℕ} {E : Set (Set (Space m))}
    {A : Set (Set (Space n))} (lo hi : Fin n → Option (Fin m)) (hr : 0 < r)
    (hf : Family false E) (hd : ∀ Y ∈ E, DimLE 1 Y)
    (hb : ∀ Y ∈ E, ∀ z ∈ Y, inBox z)
    (hA : ∀ X ∈ A, ∃ Y ∈ E, X ⊆ segments lo hi Y) :
    ∃ K B : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space 2 → Space n,
      (∀ i j, JetBound r B (fun u => g i u j)) ∧
      ∀ x ∈ X, ∃ i u, cube u ∧ g i u = x :=
  of_curve_atlas lo hi (semialgebraic hr hf hd hb) hA


/-- Every real line through a listed direction, with no bound on the
    scalar multiplier. -/
def cone {n : ℕ} (Y : Set (Space n)) : Set (Space n) :=
  {x | ∃ z ∈ Y, ∃ t : ℝ, x = fun j => t*z j}

/-- A genuine two-dimensional case of the original scaled monomial chart
problem, not an assertion that all definable surfaces are ruled. The real
scale can be zero or negative, and the conical set need not be bounded.
The K charts work simultaneously for *all* the monomials at that scale. -/
theorem scaled_cones {n : ℕ} {E A : Set (Set (Space n))}
    (hf : Family false E) (hd : ∀ Y ∈ E, DimLE 1 Y)
    (hb : ∀ Y ∈ E, ∀ z ∈ Y, inBox z ∧ ∃ j, |z j| = 1)
    (hA : ∀ X ∈ A, ∃ Y ∈ E, X ⊆ cone Y) (w : ℕ) :
    ImageCharts 2 (order 2 w) A (powers (p := 2) (b := side 2 w)) := by
  classical
  let lo : Fin n → Option (Fin n) := fun _ => none
  let hi : Fin n → Option (Fin n) := some
  let S : Set (Set (Space n)) := {X | ∃ Y ∈ portions E, X = segments lo hi Y}
  have hs (X) (hx : X ∈ S) : ∃ Y ∈ portions E, X ⊆ segments lo hi Y := by
    obtain ⟨Y,hy,rfl⟩ := hx
    exact ⟨Y,hy,Subset.rfl⟩
  have hbox : ∀ Y ∈ portions E, ∀ z ∈ Y, inBox z := by
    rintro _ ⟨_,_,_,rfl⟩ z hz
    exact hz.1
  obtain ⟨K,B,hK⟩ := semialgebraic_segments lo hi (r := order 2 w)
    (by unfold order; omega) (portions_false hf) (portions_dim hd) hbox hs
  obtain ⟨C,hC⟩ := features_jet n 2 (side 2 w) (order 2 w) B
  let J := (Bool × Fin K) × Grid 2 C
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,?_⟩
  intro X hx H
  obtain ⟨Y,hy,sub⟩ := hA X hx
  let sgn : Bool → ℝ := fun b => if b then -1 else 1
  let gset := fun b => segments lo hi (portion Y (sgn b))
  have hm (b : Bool) : gset b ∈ S := ⟨_,⟨Y,hy,sgn b,rfl⟩,rfl⟩
  choose g hg cov using fun b : Bool => hK _ (hm b)
  let v := fun (a : Bool × Fin K) u (j : Features n 2 (side 2 w)) =>
    monomial j.1 (g a.1 a.2 u) j.2
  refine ⟨fun l => v (e.symm l).1 ∘ tile (e.symm l).2,
    fun l => small_chart (hC _ (hg _ _)) _,?_⟩
  intro x hX hfeat
  obtain ⟨z,hz,t,et⟩ := sub hX
  obtain ⟨hzbox,j,hj⟩ := hb _ hy _ hz
  let a := t/H
  let y : Space n := fun l => x l/H
  have ey (l : Fin n) : y l = a*z l := by
    simp only [y,a,et]
    ring
  have ha : |a| ≤ 1 := by
    have hb' := feature_box hfeat j
    change |y j| ≤ 1 at hb'
    simpa [ey,abs_mul,hj] using hb'
  have hit : ∃ b, y ∈ gset b := by
    rcases le_total 0 a with hp|hn
    · refine ⟨false,z,⟨hzbox,z,hz,?_⟩,a,⟨hp,?_⟩,?_⟩
      · simp [sgn]
      · simpa [abs_of_nonneg hp] using ha
      intro j
      simpa [lo,hi,slot] using (ey j).symm
    · let z' : Space n := fun j => -z j
      refine ⟨true,z',⟨?_,z,hz,?_⟩,-a,⟨neg_nonneg.mpr hn,?_⟩,?_⟩
      · intro l
        simpa [z'] using hzbox l
      · intro l
        simp [z',sgn,div_eq_mul_inv]
      · simpa [abs_of_nonpos hn] using ha
      intro j
      simpa [lo,hi,slot,z'] using (ey j).symm
  obtain ⟨b,hy'⟩ := hit
  obtain ⟨i,u,hu,he⟩ := cov b _ hy'
  obtain ⟨a',u',hu',eu⟩ := tiles_cover C hu
  refine ⟨e ((b,i),a'),u',hu',?_⟩
  simp only [e.symm_apply_apply,Function.comp_apply,v,eu,he]
  rfl

end Ruled
end EAC.ResultI.Count.HP.Uniform
end
