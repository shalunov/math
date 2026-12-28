import IUWallRank
import IUBands

/-!
Finite-local sharp dimension. Finitely many vertices in one component
are colored with d+1 colors with bounds independent of the finite set,
the root and the component. These are ambient path distances.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
variable {C : G.ConnectedComponent}

open Thin
variable {D : ℕ}

/-- A coloring of every finite patch, with a common diameter bound. -/
def Local (G : SimpleGraph X) (D : ℕ) :=
  ∀ r : ℕ, ∃ b : ℕ, ∀ (C : G.ConnectedComponent) (S : Set X), S.Finite → S ⊆ C.supp →
    ∃ c : X → Fin (D+1), ∀ i, Bound G r {x | x ∈ S ∧ c x = i} b

variable (M : Median G) (hD : CubeBound G D)

include hD
theorem patchWidth (x y : V C) : Chains.Width (cuts M x y) D := by
  intro A sub anti
  apply crossbound M hD
  intro h hh k hk ne
  have e : ¬ h.val ⊆ k.val := fun e => anti _ hh _ hk (lt_of_le_of_ne e ne)
  have l : ¬ k.val ⊆ h.val := fun l => anti _ hk _ hh (lt_of_le_of_ne l ne.symm)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp l
  obtain ⟨a,b⟩ := (cut_iff M).mp (sub hh)
  obtain ⟨c,f⟩ := (cut_iff M).mp (sub hk)
  exact ⟨⟨x,a,c⟩,Set.not_subset.mp e,⟨z,hz',hz⟩,⟨y,b,f⟩⟩

def patch (o : V C) (Y : Finset (V C)) := Y.biUnion (cuts M o)

theorem patchNarrow (o : V C) (Y : Finset (V C)) : Narrow (patch M o Y) D := by
  intro h hh
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hh
  have a := ((cut_iff M).mp hx).2
  apply (patchWidth M hD o x).mono
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp h₁
  exact (cut_iff M).mpr ⟨((cut_iff M).mp hz).1,fun t => a (h₂.le t)⟩

theorem patchIdeal (o : V C) (Y : Finset (V C)) (x : V C) (hx : x ∈ Y) :
    Ideal (patch M o Y) D (cuts M o x) := by
  refine ⟨fun _ ht => mem_biUnion.mpr ⟨x,hx,ht⟩,patchWidth M hD o x,?_⟩
  intro h hh k hk le
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp hk
  exact (cut_iff M).mpr ⟨((cut_iff M).mp hz).1,fun t => ((cut_iff M).mp hh).2 (le t)⟩

def radius (D r : ℕ) := recover D (steps D r) (err D (steps D r))

include M in
theorem patchColor (Y : Finset (V C)) (r : ℕ) :
    ∃ (c : V C → Fin (D+1)) (s : V C → Finset (H C)),
      (∀ x ∈ Y, ∀ y ∈ Y, d x y ≤ r → c x = c y → s x = s y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, c x = c y → s x = s y → d x y ≤ radius D r + radius D r) := by
  obtain ⟨z,hz⟩ := C.nonempty_supp
  let o : V C := ⟨z,hz⟩
  let n := steps D r
  let g := L D ^ n * r
  let J := cuts M o
  have hj (x) (hx : x ∈ Y) := patchIdeal M hD o Y x hx
  obtain ⟨Q,_,hp⟩ := Thin.iterate (patchNarrow M hD o Y) n
  obtain ⟨W,hw,ht⟩ := normalize hp
  have b : (D+1)*g < (L D+1)^n := gap D r
  have sel (x : V C) : ∃ i : Fin (D+1), x ∈ Y → Safe Q g i.val (W (J x)) := by
    by_cases hx : x ∈ Y
    · obtain ⟨i,hi⟩ := band hw ht (hj x hx) b
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun e => (hx e).elim⟩
  choose c hc using sel
  let s (x : V C) := view Q g (c x).val (W (J x))
  have close (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (l : d x y ≤ r) (e : c x = c y) :
      s x ⊆ s y := by
    have a : (J x \ J y).card ≤ r :=
      (Nat.le_add_right _ _).trans ((hamm M o x y).symm.trans_le l)
    unfold s
    rw [← e]
    refine view_sub hw (hj x hx) (hj y hy) ?_ (hc x hx)
    convert a using 2
    ext; simp [J]
  have back (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (e : c x = c y) (v : s x = s y) :
      (J x \ J y).card ≤ radius D r := by
    unfold s at v
    rw [← e] at v
    convert view_back hw (hj x hx) (hj y hy)
      ((Nat.mul_le_mul_right _ (c x).isLt.le).trans_lt b) (subset_of_eq v) using 2
    ext; simp [J]
    rfl
  refine ⟨c,s,fun x hx y hy l e => Subset.antisymm (close x hx y hy l e)
    (close y hy x hx ((sym y x).trans_le l) e.symm),?_⟩
  intro x hx y hy e v
  rw [hamm M o]
  exact Nat.add_le_add (back x hx y hy e v) (back y hy x hx e.symm v.symm)

include M in
theorem localSharp : Local G D := by
  intro r
  refine ⟨radius D r + radius D r,?_⟩
  intro C S fin sub
  let Y := (fin.preimage (f:=@Subtype.val X (· ∈ C.supp)) Subtype.val_injective.injOn).toFinset
  have mem (x : V C) (h : x.val ∈ S) : x ∈ Y := by simpa [Y] using h
  obtain ⟨c,s,cl,bd⟩ := patchColor M hD Y r
  let color (x : X) := if h : x ∈ C.supp then c ⟨x,h⟩ else 0
  let sig (x : X) := if h : x ∈ C.supp then s ⟨x,h⟩ else ∅
  have co (x : V C) : color x.val = c x := by unfold color; rw [dite_eq_left x.property]
  have si (x : V C) : sig x.val = s x := by unfold sig; rw [dite_eq_left x.property]
  refine ⟨color,?_⟩
  intro i a b f
  have eq : sig a = sig b := by
    induction f with
    | start => rfl
    | @step y z e l h ih =>
      let u : V C := ⟨y,sub e.right.1⟩
      let v : V C := ⟨z,sub h.1⟩
      have same := (co u).symm.trans (e.right.2.trans (h.2.symm.trans (co v)))
      exact ih.trans ((si u).trans ((cl _ (mem u e.right.1) _ (mem v h.1)
        (d_near.mpr l) same).trans (si v).symm))
  let u : V C := ⟨a,sub f.left.1⟩
  let v : V C := ⟨b,sub f.right.1⟩
  exact d_near.mp (bd _ (mem u f.left.1) _ (mem v f.right.1)
    ((co u).symm.trans (f.left.2.trans (f.right.2.symm.trans (co v))))
    ((si u).symm.trans (eq.trans (si v))))

end IUMedian
