module
public import PadCharts14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Product14
variable {p n r N : ℕ} {b : Bool}

def enc {I : Type} (b : Bool) (g : (I → ℝ) → Space p → Space n) :=
  ∀ j, SliceGraph b (fun x v => g x v j)
def boxed {p n : ℕ} (S : Set (Space p)) (g : Space p → Space n) :=
  (∀ v∈ S, inBox v) ∧ ∀ v∈ S, inBox (g v)

/-- The reduced normalized problem has no dimension or rank problem left:
the source is literally open and every genuine first partial is bounded by 1. -/
def OpenGate (b : Bool) (p n N r : ℕ) :=
  ∀ {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space p)} {f : (I → ℝ) → Space p → Space n},
    Format b F → enc b f → ∃ K B, ∀ x, boxed (F x) (f x) → IsOpen (F x) →
      (∀ z∈ F x, ContDiffAt ℝ N (f x) z ∧
        ∀ j i, |SurfaceSigns.part (fun w => f x w j) z i| ≤ 1) → cover p r K B (f x '' F x)

def Images (b : Bool) (p n r : ℕ) :=
  ∀ {I : Type} [Fintype I] {m : ℕ} {F : (I → ℝ) → Set (Space m)} {f : (I → ℝ) → Space m → Space n},
    Format b F → enc b f → ∃ K B, ∀x, DimLE p (F x) → boxed (F x) (f x) → cover p r K B (f x '' F x)

def COV {J : Type} (p r : ℕ) (P : J → Prop) (F : J → Set (Space n)) :=
  ∃ K B, ∀x, P x → cover p r K B (F x)

theorem join {A J : Type} [Fintype J] {P : A → Prop} {S : J → A → Set (Space n)} {T : A → Set (Space n)}
    (H : ∀j, COV p r P (S j)) (hs : ∀x, P x → ∀z∈ T x, ∃j, z ∈ S j x) : COV p r P T := by
  classical
  choose k a H using H
  obtain ⟨B,hB⟩ := Finite.bddAbove_range a
  exact ⟨Fintype.card (Σ j, Fin (k j)),B,fun x hx => gather (k := k) (fun j => S j x)
    (fun j => increase (H j x hx) (hB (mem_range_self j))) (hs x hx)⟩

theorem one_step [Nonempty (Fin (p+1))] (un : Tameness b) (hN : 0 < N)
    (old : Images b p n r) (norm : OpenGate b (p+1) n N r)
    {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space (p+1))} (hF : Format b F)
    {f : (I → ℝ) → Space (p+1) → Space n} (hf : enc b f) :
    COV (p+1) r (fun x => boxed (F x) (f x)) (fun x => f x '' F x) := by
  classical
  obtain ⟨U,hU,hu⟩ := generic_smooth_maps un N hf
  let D (x : I → ℝ) := F x ∩ U x
  have hD : Format b D := hF.conj hU
  have reg (x) (z) (hz : z∈ D x) : ContDiffAt ℝ N (f x) z := (hu x).2.2.2 z hz.2
  let E (x : I → ℝ) := F x \ U x
  have hE : Format b E := hF.conj hU.neg
  let good (x : I → ℝ) := boxed (F x) (f x)
  have baseE : COV (p+1) r good (fun x => f x '' E x) := by
    obtain ⟨K,B,H⟩ := old hE hf
    refine ⟨K,B,fun x hx => pad_cover (H x ?_ ⟨fun _ hv => hx.1 _ hv.1,fun _ hv => hx.2 _ hv.1⟩)⟩
    exact VectorPivot14.shrink_dim (fun _ hv => hv.2) (hu x).2.2.1
  choose k G hG get using fun s : Index (p+1) n => inverse_ranks un.scalar hD hf s hN
  let J := Σ s : Index (p+1) n, Fin (k s)
  let W (a : J) := G a.1 a.2
  let S (a : J) := sheet D f a.1 (W a)
  let H (a : J) (x : I → ℝ) := f x ∘ W a x
  have hH (a : J) : enc b (H a) := fun j => comp_graph (g := fun x v => f x v j) (hG a.1 a.2) (hf j)
  have hS (a : J) : Format b (S a) := sheet_format hD hf a.1 (hG a.1 a.2)
  choose A hA prop deriv using fun a : J => sheet_split un hD hf a.1 (hG a.1 a.2) hN
  have box (a : J) (x) (hx : good x) : boxed (S a x) (H a x) :=
    ⟨fun _ hv => sheet_box hv (fun _ hz => hx.1 _ hz.1) (fun _ hz => hx.2 _ hz.1),
      fun _ hv => hx.2 _ hv.1.1⟩
  have full (a : J) : COV (p+1) r good (fun x => H a x '' S a x) := by
    let V (j : Bool) (x : I → ℝ) := if j then A a x else S a x \ A a x
    apply join (S := fun j x => H a x '' V j x)
    · intro j
      cases j with
      | false =>
        have hV : Format b (V false) := (hS a).conj (hA a).neg
        obtain ⟨K,B,Q⟩ := old hV (hH a)
        exact ⟨K,B,fun x hx => pad_cover (Q x (prop a x).2.2
          ⟨fun _ hv => (box a x hx).1 _ hv.1,fun _ hv => (box a x hx).2 _ hv.1⟩)⟩
      | true =>
        obtain ⟨K,B,Q⟩ := norm (hA a) (hH a)
        exact ⟨K,B,fun x hx => Q x ⟨fun _ hv => (box a x hx).1 _ ((prop a x).2.1 hv),
          fun _ hv => (box a x hx).2 _ ((prop a x).2.1 hv)⟩ (prop a x).1 (deriv a x (reg x))⟩
    rintro x _ z ⟨v,hv,rfl⟩
    by_cases h : v∈A a x
    · exact ⟨true,v,h,rfl⟩
    exact ⟨false,v,⟨hv,h⟩,rfl⟩
  let V (j : Option J) x := j.elim (f x '' E x) (fun a => H a x '' S a x)
  apply join (S := V)
  · rintro (_|a)
    · exact baseE
    exact full a
  rintro x _ z ⟨w,hw,rfl⟩
  by_cases h : w∈U x
  · obtain ⟨s,hs⟩ := max_exists (f x) w
    let v := minorMap (f x) s w
    have hW : w ∈ fibre D f s x v := ⟨⟨hw,h⟩,hs,rfl⟩
    obtain ⟨i,ei⟩ := get s x (reg x) v w hW
    refine ⟨some ⟨s,i⟩,v,?_,congrArg (f x) ei⟩
    change G s i x v ∈ fibre D f s x v
    rwa [ei]
  exact ⟨none,w,⟨hw,h⟩,rfl⟩

end EAC.ResultI.Count.HP.Uniform.Minor14
end
