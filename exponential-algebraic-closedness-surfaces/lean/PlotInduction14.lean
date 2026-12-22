module
public import ClockedImages14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Capture14 Trace14 Product14
variable {I : Type} {n p r m d : ℕ} {b : Bool}

def Finish (b : Bool) (p n m d r : ℕ) := ∀ {I : Type} [Fintype I] {Y : (I→ℝ)→Set (Space n)},
  Plots b p n m d Y → ExactBank b (p+1) r (fun x => ∀z∈Y x, inBox z) Y

theorem chart_sweep (un : Tameness b) (prev : ∀k, 0<k → NamedImages b p n k) (close : Finish b p n m d r) :
    NamedImages b (p+1) n r := by
  classical
  intro I inst q F f hF hf
  obtain ⟨D,g,hg,hD,cg⟩ := intrinsic_exact un.scalar un hF (p:=p+1) (by omega)
  let H (i : Fin D) (x : I→ℝ) := f x ∘ g i x
  have hH (i : Fin D) : enc b (H i) := fun j => comp_graph (g := fun x v => f x v j) (hg i) (hf j)
  let S i := boxed_image (activeImage F (g i)) (H i)
  apply exact_join (S := S)
  · intro i
    let k := max m d + 1
    have out := from_named_slices un (m := m) (r := d) (k := k) (by dsimp[k];omega) (by dsimp[k];omega)
      (prev k (by dsimp[k];omega)) (hD i) (hH i)
    exact (close out).guard (fun _ _ _ hz => by obtain ⟨v,hv,rfl⟩ := hz;exact hv.2.2)
  · rintro x _ i y ⟨v,hv,rfl⟩
    exact ⟨g i x v,hv.1.2.2,rfl⟩
  rintro x hx y ⟨v,hv,rfl⟩
  have hi : v ∈ {w ∈ F x | inBox w} := ⟨hv,hx.2.1 _ hv⟩
  rw [cg x hx.1] at hi
  obtain ⟨i,w,hw,eq⟩ := mem_iUnion.mp hi
  refine ⟨i,w,⟨hw,hw.1,?_⟩,congrArg (f x) eq⟩
  exact hx.2.2 _ hw.2.2

theorem named_all [NeZero n] (un : Tameness b)
    (finish : ∀ q r, 2≤q → 0<r → ∃m d, Finish b q n m d r) (p : ℕ) :
    ∀r, 0<r → NamedImages b (p+2) n r := by
  induction p with
  | zero => exact fun _ hr => named_images_two un hr
  | succ p ih =>
    intro r hr
    obtain ⟨m,d,h⟩ := finish (p+2) r (by omega) hr
    exact chart_sweep un ih h

theorem named_strong {p n : ℕ} (h : NamedImages b p n (r+1)) (A : Set (Set (Space n))) (ha : Family b A)
    (hd : ∀X∈A, DimLE p X) (hb : ∀X∈A, ∀z∈X, inBox z) : ∃ K B, ∀X∈A, StrongCover p r K B X := by
  obtain ⟨I,inst,F,hF,hA⟩ := ha
  obtain ⟨_,_,K,B,H⟩ := h hF (f := fun _ z => z) (fun j _ _ _ _ _ _ hz hy => eq (hz j) hy)
  refine ⟨K,B,?_⟩
  intro X hX
  obtain ⟨x,rfl⟩ := hA X hX
  obtain ⟨g,hg,hit⟩ := H x ⟨hd _ hX,hb _ hX,hb _ hX⟩
  apply strong_cover_higher (s := r+1) _ (Nat.lt_succ_self r)
  refine ⟨g,hg,?_⟩
  intro z hz
  obtain ⟨i,_,_,v,hv,he⟩ := hit z (by simpa using hz)
  exact ⟨i,v,hv,he⟩
end EAC.ResultI.Count.HP.Uniform.Minor14
end
