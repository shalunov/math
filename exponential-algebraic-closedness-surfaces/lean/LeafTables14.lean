module
public import LocalJoint14
public import ManyRow14
public import HorizontalTransfer14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceSigns ManyJet14 HorizontalChain14
variable {p : ℕ}
def row (f : Space (p+1) → ℝ) (a : Index p) := SurfaceSigns.mixed f ((letters p a).map Fin.succ)
def tab (f : Space (p+1) → ℝ) (t : ℝ) : Data p := fun a => leaf (row f a) t
def Bounded (k B : ℕ) (f : Space (p+1) → ℝ) (t : ℝ) := Coherent k (tab f t) ∧ TableBound k B (tab f t)
def LocalTable (k : ℕ) (f : Space (p+1) → ℝ) (t : ℝ) := ∃ B, ∀ᶠ s in 𝓝 t, Bounded k B f s

theorem tab_word (w : List (Fin p)) (f : Space (p+1) → ℝ) (t : ℝ) :
    leaf (SurfaceSigns.mixed f (w.map Fin.succ)) t = SurfaceSigns.mixed (leaf f t) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext y;change delta i.succ (SurfaceSigns.mixed f (w.map Fin.succ)) (Local.put t y) = _
    rw [delta_leaf,ih];rfl
theorem tab_eq (f : Space (p+1) → ℝ) (t : ℝ) (a : Index p) :
    tab f t a = SurfaceSigns.mixed (leaf f t) (letters p a) := tab_word _ _ _
theorem tab_zero (f : Space (p+1) → ℝ) (t : ℝ) : tab f t 0 = leaf f t := by
  rw [tab_eq,letters_zero];rfl
theorem row_form {I : Type} {b : Bool} {f : (I→ℝ) → Space (p+1) → ℝ} (hf : SurfaceCount.SliceGraph b f) (a : Index p) :
    SurfaceCount.SliceGraph b (fun x => row (f x) a) := mixedForm hf _

theorem weak_congr {D E : Data p} {r : ℕ} (hd : Coherent r D)
    (he : ∀a,(∀ i,a i≤r) → EqOn (D a) (E a) {u|cube u}) : Coherent r E := by
  intro a ha x y hx hy t ht
  have h := hd a ha x y hx hy t ht
  have hz := segment hx hy ht
  have mixC : Continuous (mix x y) := continuous_pi fun i => by dsimp [mix];fun_prop
  have ef : (fun s => E a (mix x y s)) =ᶠ[𝓝 t] fun s => D a (mix x y s) := by
    filter_upwards [mixC.continuousAt.eventually ((cube_open p).mem_nhds hz)] with s hs
    exact (he a (fun j => (ha j).le) hs).symm
  have ev (i : Fin p) : D (bump a i) (mix x y t) = E (bump a i) (mix x y t) :=
    he _ (fun j => by have := ha j;unfold bump;split <;> omega) hz
  simpa only [←ev] using h.congr_of_eventuallyEq ef

theorem tab_ident {D : Data p} {f : Space (p+1) → ℝ} {t : ℝ} {k : ℕ}
    (hc : StrongCoherent k D) (H : EqOn (D 0) (leaf f t) {u|cube u}) :
    ∀ a,(∀ i,a i≤k) → EqOn (D a) (tab f t a) {u|cube u} := by
  intro a ha y hy
  rw [tab_eq]
  have e : Geo.orderOf (letters p a) = a := funext fun i => by rw [VectorPivot14.ord_count,letters_count]
  have g : D 0 =ᶠ[𝓝 y] leaf f t := by
    filter_upwards [(cube_open p).mem_nhds hy] with z hz;exact H hz
  rw [←(SurfaceSigns.mixed_germ g (letters p a)).self_of_nhds]
  simpa only [e] using (hc.mixed_eq (letters p a) (fun i => e.symm ▸ ha i) hy).symm
theorem bounded_of_exact {D : Data p} {f : Space (p+1) → ℝ} {t : ℝ} {k B : ℕ}
    (hc : StrongCoherent k D) (hb : TableBound k B D) (H : EqOn (D 0) (leaf f t) {u|cube u}) :
    Bounded k B f t := by
  have he := tab_ident hc H
  exact ⟨weak_congr hc.weak he,fun a ha v hv => (he a ha hv) ▸ hb a ha v hv⟩

theorem bounded_mono {k l B : ℕ} {f : Space (p+1) → ℝ} {t} (h : Bounded k B f t) (hl : l≤k) :
    Bounded l B f t := ⟨fun a ha => h.1 a (fun i => (ha i).trans_le hl),
    fun a ha => h.2 a (fun i => (ha i).trans hl)⟩
theorem local_mono {k l : ℕ} {f : Space (p+1) → ℝ} {t} (h : LocalTable k f t) (hl : l≤k) :
    LocalTable l f t := by obtain ⟨B,H⟩ := h;exact ⟨B,H.mono (fun _ g => bounded_mono g hl)⟩
theorem local_eventually {k : ℕ} {f : Space (p+1) → ℝ} {t} (h : LocalTable k f t) :
    ∀ᶠ s in 𝓝 t, LocalTable k f s := by
  obtain ⟨B,H⟩ := h
  exact H.eventually_nhds.mono (fun s h => ⟨B,h⟩)

theorem shifted {D : Data p} {k l : ℕ} (a : Index p) (h : StrongCoherent k D) (hb : ∀i,a i+l ≤ k) :
    StrongCoherent l (fun d => D (a+d)) := by
  intro d hd x y hx hy act t ht
  have E (i : Fin p) : bump (a+d) i = a + bump d i := by funext j;simp [bump,Nat.add_assoc]
  have H := h (a+d) (fun i => by have:=hb i;have:=hd i;change a i + d i ≤ k;omega) x y hx hy
    (fun i hi => by have:=hb i;have:=act i hi;change a i+d i<k;omega) t ht
  simpa only [E] using H

theorem shift_bounded {f : Space (p+1)→ℝ} {k l B : ℕ} {t : ℝ} (h : Bounded k B f t) (a : Index p)
    (hk : 0<k) (slack : ∀ i,a i+l<k) : Bounded l B (row f a) t := by
  let D := tab f t
  have h' : StrongCoherent (k-1) D := strong_of_higher h.1 (by omega)
  apply bounded_of_exact (D:=fun d => D (a+d)) (shifted a h' (fun i => by have:=slack i;omega))
    (fun d hd y hy => h.2 (a+d) (fun i => by have:=slack i;have:=hd i;change a i+d i≤k;omega) y hy)
  simp only [D,add_zero,tab];exact fun _ _ => rfl

end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
