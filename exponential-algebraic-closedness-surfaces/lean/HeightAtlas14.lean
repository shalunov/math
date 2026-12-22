module
public import FibreSlope14
public import ComposeCatalogue14
public import FullReady14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

def SideBound (r C : ℕ) (G : Space 2 → Space 2) (f : Space 2 → ℝ) :=
  ∀ a ∈ Ioo (0:ℝ) 2, ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 2,
    |iteratedDeriv j (fun y => f (G ![a,y])) t| ≤ C

/-- Same exact base on the entire extended domain, and true vertical height
derivatives bounded through r. Horizontal and mixed jets are not asserted. -/
def HeightCover (r K C : ℕ) (D : Set (Space 2)) (f : Space 2 → ℝ) :=
  ∃ G : Fin K → Space 2 → Space 2, ∀ v ∈ D, ∃ i,
    (∀ u, twice u → G i u ∈ D) ∧ (∃ u, cube u ∧ G i u = v) ∧ SideBound r C (G i) f

def PreparedCover (W : Set (Space 2 → Space 2)) (r K C : ℕ) (D : Set (Space 2)) (f : Space 2 → ℝ) :=
  ∃ G : Fin K → Space 2 → Space 2, ∀ v ∈ D, ∃ i, G i ∈ W ∧
    (∀ u, twice u → G i u ∈ D) ∧ (∃ u, cube u ∧ G i u = v) ∧ SideBound r C (G i) f ∧
    ∀ k u, twice u → DifferentiableAt ℝ (SurfaceSigns.mixed (f ∘ G i) (List.replicate k 1)) u

theorem PreparedCover.forget {W r K C D f} (h : PreparedCover W r K C D f) : HeightCover r K C D f := by
  obtain ⟨G,H⟩ := h
  refine ⟨G,?_⟩
  intro v hv
  obtain ⟨i,_,hi,he,hb,_⟩ := H v hv
  exact ⟨i,hi,he,hb⟩

def ReadyCover (W : Set (Space 2 → Space 2)) (m r K C : ℕ) (D : Set (Space 2)) (f : Space 2 → ℝ) :=
  ∃ G : Fin K → Space 2 → Space 2, ∀ v ∈ D, ∃ i, G i ∈ W ∧
    (∀ u, twice u → G i u ∈ D) ∧ (∃ u, cube u ∧ G i u = v) ∧ SideBound r C (G i) f ∧
    (∀ k u, twice u → DifferentiableAt ℝ (SurfaceSigns.mixed (f ∘ G i) (List.replicate k 1)) u) ∧
    (∀ j, SideBound r C (G i) (fun u => u j)) ∧
    (∀ u, twice u → ContDiffAt ℝ m (G i) u ∧ ContDiffAt ℝ m (f ∘ G i) u)

theorem ReadyCover.forget {W m r K C D f} (h : ReadyCover W m r K C D f) : PreparedCover W r K C D f := by
  obtain ⟨G,H⟩ := h
  refine ⟨G,?_⟩
  intro v hv
  obtain ⟨i,hi,hg,he,hb,hd,_⟩ := H v hv
  exact ⟨i,hi,hg,he,hb,hd⟩

theorem tame_ready {b : Bool} (scalar : Scalar b) {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ∃ W : Set (Space 2 → Space 2), Catalogue b W ∧ ∃ K C, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, |f x v| ≤ 1) → ReadyCover W m r K C (F x) (f x) := by
  classical
  let W := (Finset.range (r+1)).image (fun k => List.replicate (k+1) (1 : Fin 2))
  have hw (k : ℕ) (hk : k ≤ r) : List.replicate (k+1) (1 : Fin 2) ∈ W :=
    Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  obtain ⟨M,N,hM,hN,K,B,L,C,H⟩ := two_stage_b scalar hF hf (fun x v hv => by
    obtain ⟨h,a,e,_⟩ := hlocal x v hv;exact ⟨h,a,e⟩) W (r := m+1) (by omega)
  obtain ⟨bound,hbound⟩ := actual_uniform hr 2
  obtain ⟨coord,hcoord⟩ := coordinate_power hr
  let J := Fin K × (W → Fin 3) × Fin L × Option Bool
  let e := Fintype.equivFin J
  refine ⟨verticalCharts r (chained M N),vertical_catalogue (chain_catalogue hM hN),Fintype.card J,max bound coord,?_⟩
  intro x box val
  obtain ⟨base,g,jetB,jetG,hit⟩ := H x box
  let G (i : Fin K) (s : W → Fin 3) (l : Fin L) := base i ∘ (twiceArg ∘ g i s l)
  let chart (j : J) (u : Space 2) := G j.1 j.2.1 j.2.2.1 ![u 0,vert r j.2.2.2 (u 1)]
  refine ⟨fun i => chart (e.symm i),?_⟩
  intro v hv
  obtain ⟨i,s,l,bi,ri,gt,st,guard,dom,⟨u,hu,ev⟩,jets⟩ := hit v hv
  obtain ⟨side,z,hz,ez⟩ := vert_cover hr (hu 1)
  let w : Space 2 := ![u 0,z]
  have hw' : cube w := by intro j;fin_cases j;exact hu 0;exact hz
  let j : J := (i,s,l,side)
  refine ⟨e j,?_⟩
  simp only [e.symm_apply_apply]
  have hd : ∀ u, twice u → G i s l u ∈ F x := dom
  have inside (a t : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
      twice (![a,vert r side t] : Space 2) := twice_vec ha
    ⟨(vert_inside hr side ht).1,(vert_inside hr side ht).2.trans (by norm_num)⟩
  refine ⟨⟨G i s l,⟨base i,bi,g i s l,ri,rfl⟩,side,rfl⟩,(fun u hu => hd _ (inside _ _ (hu 0) (hu 1))),⟨w,hw',?_⟩,?_,?_,?_,?_⟩
  · change G i s l ![u 0,vert r side z] = v
    have ee : (![u 0,u 1] : Space 2) = u := by funext k;fin_cases k <;> rfl
    rw [ez,ee];exact ev
  rotate_left
  · intro k u hu
    exact prepared_jet_diff st hd (fun v hv => by
      obtain ⟨h,ha,he,_⟩ := hlocal x v hv;exact ⟨h,ha,he⟩) hr side hu k
  · intro j a ha k hk t ht
    have raw := hcoord (G i s l) gt (fun v hv => box _ (hd v hv))
    have res := restore (H := fun a t => (G i s l ![a,t]) j)
      (fun a ha k hk t ht => raw a ha j k hk t ht) side a ha k hk t ht
    exact res.trans (by exact_mod_cast le_max_right bound coord)
  · intro u hu
    apply powered_smooth hd (fun v hv => by obtain ⟨h,ha,he,_⟩ := hlocal x v hv;exact ⟨h,ha,he⟩) hr side _ hu
    exact composed_smooth (by omega : m < m+1) (fun j => (jetB i j).2) (fun j => (jetG i s l j).2) guard
  let U (a t : ℝ) := f x (G i s l ![a,t])
  have hv' (a) (ha : a ∈ Ioo (0:ℝ) 2) (t) (ht : t ∈ Ioo (0:ℝ) 1) : |U a t| ≤ 1 :=
    val _ (hd _ (twice_vec ha ⟨ht.1,ht.2.trans (by norm_num)⟩))
  have hd' (a) (ha : a ∈ Ioo (0:ℝ) 2) (t) (ht : t ∈ Ioo (0:ℝ) 2) : |deriv (U a) t| ≤ (2:ℕ) :=
    fibre_slope gt hd box (hlocal x) ha ht
  have H' := hbound U hv' hd' (fun a ha => (jets a ha 0 (hw 0 (Nat.zero_le _))).1)
    (fun a ha k _ hk => (jets a ha k (hw k hk)).2)
  intro a ha k hk t ht
  exact (restore H' side a ha k hk t ht).trans (by exact_mod_cast le_max_left bound coord)

theorem ready_height_atlas {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format false F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ∃ W : Set (Space 2 → Space 2), Catalogue false W ∧ ∃ K C, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, |f x v| ≤ 1) → ReadyCover W m r K C (F x) (f x) := tame_ready scalar_false hF hf hlocal hr m

theorem prepared_height_atlas {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format false F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue false W ∧ ∃ K C, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, |f x v| ≤ 1) → PreparedCover W r K C (F x) (f x) := by
  obtain ⟨W,hW,K,C,H⟩ := ready_height_atlas hF hf hlocal hr 1
  exact ⟨W,hW,K,C,fun x hx hv => (H x hx hv).forget⟩

theorem height_atlas {I : Type} [Fintype I] {F : (I → ℝ) → Set (Space 2)} (hF : Format false F)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (hlocal : ∀ x v, v ∈ F x → ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧
      f x =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {r : ℕ} (hr : 0 < r) :
    ∃ K C, ∀ x, (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, |f x v| ≤ 1) → HeightCover r K C (F x) (f x) := by
  obtain ⟨_,_,K,C,H⟩ := prepared_height_atlas hF hf hlocal hr
  exact ⟨K,C,fun x hx hv => (H x hx hv).forget⟩

/-- Specialization to the unique, non-switching Thom sheet of a real
polynomial over its dominant sector. No regularity assumption remains. -/
theorem thom_ready {I : Type} [Fintype I] (q : Equation I 2) (j : Fin 3)
    {F : (I → ℝ) → Set (Space 3)} (hF : Format false F) (hs : ∀ x, F x ⊆ sector q j x)
    (s : Tags q j) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ∃ W : Set (Space 2 → Space 2), Catalogue false W ∧ ∃ K C, ∀ x, ReadyCover W m r K C (sheetDomain q j F s x) (sheetFn (orientation j) (tagged q j F s) x) := by
  let e := orientation j
  let T := tagged q j F s
  let g := sheetFn e T
  let D := sheetDomain q j F s
  have hT := tagged_format q j hF s
  have hG : SliceGraph false g := sheetFn_form e hT
  have hD : Format false D := domain_form e hT hG
  obtain ⟨W,hW,K,C,H⟩ := ready_height_atlas hD hG (fun x v hv => by
    obtain ⟨h,ha,_,he,hs',_,_⟩ := local_sheet q j hs s x v hv
    exact ⟨h,ha,he,hs' 1⟩) hr m
  refine ⟨W,hW,K,C,fun x => H x ?_ ?_⟩
  · intro v hv k
    have H := (hs x hv.1).1.1 (e k.succ)
    change |putL e (v,g x v) (e k.succ)| ≤ 1 at H
    simpa only [putL_coord,Local.put,Fin.cons_succ] using H
  intro v hv
  have H := (hs x hv.1).1.1 (e 0)
  change |putL e (v,g x v) (e 0)| ≤ 1 at H
  simpa only [putL_coord,Local.put,Fin.cons_zero] using H

theorem thom_prepared {I : Type} [Fintype I] (q : Equation I 2) (j : Fin 3)
    {F : (I → ℝ) → Set (Space 3)} (hF : Format false F) (hs : ∀ x, F x ⊆ sector q j x)
    (s : Tags q j) {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue false W ∧ ∃ K C, ∀ x, PreparedCover W r K C (sheetDomain q j F s x) (sheetFn (orientation j) (tagged q j F s) x) := by
  obtain ⟨W,hW,K,C,H⟩ := thom_ready q j hF hs s hr 1
  exact ⟨W,hW,K,C,fun x => (H x).forget⟩

theorem thom_height {I : Type} [Fintype I] (q : Equation I 2) (j : Fin 3)
    {F : (I → ℝ) → Set (Space 3)} (hF : Format false F) (hs : ∀ x, F x ⊆ sector q j x)
    (s : Tags q j) {r : ℕ} (hr : 0 < r) :
    ∃ K C, ∀ x, HeightCover r K C (sheetDomain q j F s x) (sheetFn (orientation j) (tagged q j F s) x) := by
  obtain ⟨_,_,K,C,H⟩ := thom_prepared q j hF hs s hr
  exact ⟨K,C,fun x => (H x).forget⟩

end EAC.ResultI.Count.HP.Uniform.Trace14
end
