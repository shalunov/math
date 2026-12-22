module
public import NamedImages14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 Exact14
open Geo.VectorRow14
variable {I : Type} [Fintype I] {n : ℕ} [NeZero n]

theorem ambient_guard {b : Bool} (u : Scalar b) {M : Set (Space 2 → Space n)} (hM : Catalogue b M)
    (r K B : ℕ) :
    ∃ W, Catalogue b W ∧ ∃ L C, ∀ X : Set (Space n), (∀ z∈X, inBox z) →
      AmbientReady M (2*r+1) (2*r) K B X → Guard W r (K*L) C X := by
  classical
  let m := 2*r+1
  obtain ⟨W,hW,L,C,step⟩ := VectorRow14.iterate_rows u r hM m 0 r B (by dsimp [m];omega)
  refine ⟨W,hW,L,max C 1,?_⟩
  intro X xbox ready
  obtain ⟨G,hG⟩ := ready
  let good i := G i ∈ M ∧ RowState m 0 (r+r) B (G i) ∧ ∀ v,cube v → G i v ∈ X
  have pick (i : Fin K) : ∃ g : Fin L → Space 2 → Space n, good i → ∀ v,cube v → ∃ j,
      g j ∈ W ∧ RowState m r r C (g j) ∧ (∀ z,cube z → ∃ t,cube t ∧ g j z = G i t) ∧
      ∃ t,cube t ∧ g j t = G i v := by
    by_cases h : good i
    · obtain ⟨q,hq⟩ := step _ h.1 h.2.1
      exact ⟨q,fun _ => by simpa only [Nat.zero_add] using hq⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose g hg using pick
  let strong (a : Fin K × Fin L) := RowState m r r C (g a.1 a.2) ∧ ∀ v,cube v → inBox (g a.1 a.2 v)
  let f (a : Fin K × Fin L) : Space 2 → Space n := if strong a then g a.1 a.2 else fun _ _ => 1
  let e := finProdFinEquiv (m := K) (n := L)
  refine ⟨fun i => f (e.symm i),?_,?_⟩
  · intro i j;by_cases h : strong (e.symm i)
    · simpa [f,h] using (row_to_strong (by dsimp [m];omega) h.1 h.2 j).weak.mono (Nat.le_max_left C 1)
    simpa [f,h] using (unit_jet 2 r).mono (Nat.le_max_right C 1)
  intro z hz
  obtain ⟨i,hi,hin,⟨v,hv,ev⟩,hs,hb⟩ := hG z hz
  have dt {y : Space 2} (h : cube y) : twice y := fun j => ⟨(h j).1,(h j).2.trans (by norm_num)⟩
  have Gi : good i := by
    refine ⟨hi,⟨fun w hw => hs w (dt hw),?_⟩,fun w hw => hin w (dt hw)⟩
    intro j a ha l hl w hw
    obtain rfl : a=0 := by omega
    rw [←HorizontalChain14.vec_eq w,HorizontalChain14.word_iter]
    simpa only [iteratedDeriv_zero] using hb j _ (dt hw 0) l (by omega) _ (dt hw 1)
  obtain ⟨j,hj,hrow,inside,t,ht,et⟩ := hg i Gi v hv
  have stays (w) (hw : cube w) : g i j w ∈ X := by
    obtain ⟨p,hp,ep⟩ := inside w hw;rw [ep];exact Gi.2.2 _ hp
  have ok : strong (i,j) := ⟨hrow,fun w hw => xbox _ (stays w hw)⟩
  refine ⟨e (i,j),?_⟩
  simpa only [e.symm_apply_apply,f,if_pos ok] using
    (show g i j ∈ W ∧ (∀ w,cube w → g i j w ∈ X) ∧ ∃ t,cube t ∧ g i j t=z from
      ⟨hj,stays,t,ht,et.trans ev⟩)

theorem named_smooth {b : Bool} (u : Scalar b) {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : Map I n} (hf : ∀ j,SliceGraph b (coord f j)) {r : ℕ} (hr : 0<r) (P : ℕ) :
    ∃ W, Catalogue b W ∧ ∃ K B, ∀ x, (∀ v∈F x,inBox v) → (∀v∈F x,inBox (f x v)) →
      (∀ j v, v ∈ F x → ∃ h : Space 2 → ℝ, ContDiffAt ℝ (2*r+1 : ℕ) h v ∧
        (fun w => f x w j) =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ P) →
      Guard W r K B (f x '' F x) := by
  obtain ⟨M,hM,K,B,H⟩ := tame_vector u hF (f:=f) hf (r:=2*r) (by omega) (2*r+1) P
  obtain ⟨W,hW,L,C,Q⟩ := ambient_guard u hM r K B
  refine ⟨W,hW,K*L,C,fun x hx hb hs => Q _ (by rintro z ⟨v,hv,rfl⟩;exact hb v hv) (H x hx hb ?_)⟩
  simpa only [max_self] using hs
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
