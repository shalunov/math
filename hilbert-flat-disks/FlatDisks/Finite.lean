module

public import FlatDisks.Grids
public import FlatDisks.Iteration

/-!
# Geometric realization of the finite obstruction

A hypothetical bi-Lipschitz map on a grid realizes the abstract crossing
test. Iteration produces a finite compact obstruction for each Euclidean
target dimension and distortion bound, with uniform geometric constants.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section Maps
variable {n : ℕ} {A B : Set Space} {D : ℝ}

structure BL (A : Set Space) (D : ℝ) (f : Space → Y) : Prop where
  lo : ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → ‖u-v‖ ≤ ‖f u-f v‖
  hi : ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → ‖f u-f v‖ ≤ D*‖u-v‖

def pano (f : Space → Y) : Panel Y := fun x y => f (pt x y)

def shifts (q : Supply) (f : Space → Y) : Lifts n Y :=
  fun b c x y => f (liftVec q b c + pt x y)

def pull (f : Space → Y) (a : Space) (s : ℝ) : Space → Y :=
  fun u => s⁻¹ • f (sim a s u)

theorem pano_pull (f : Space → Y) (a : Space) (x y s : ℝ) :
    pano (pull f (a+pt x y) s) = zoom (fun u v => f (a+pt u v)) x y s := by
  funext u v
  rw [pano,pull,sim_pt]
  rfl

namespace BL
variable {f : Space → Y}

omit [InnerProductSpace ℝ Y] in
theorem restrict (h : BL A D f) (hb : B ⊆ A) : BL B D f :=
  ⟨fun _ hu _ hv => h.lo (hb hu) (hb hv),fun _ hu _ hv => h.hi (hb hu) (hb hv)⟩

omit [InnerProductSpace ℝ Y] in
theorem panel (h : BL A D f) {w h' : ℝ} (ha : plate w h' ⊆ A) :
    PanelLip D w h' (pano f) := by
  constructor
  · intro y hy x hx u hu
    have hh := h.hi (ha (pt_plate hx hy)) (ha (pt_plate hu hy))
    rw [pt_hor] at hh
    exact hh
  intro x hx y hy v hv
  have hh := h.hi (ha (pt_plate hx hy)) (ha (pt_plate hx hv))
  rw [pt_ver] at hh
  exact hh

theorem scaled (h : BL A D f) {s : ℝ} {a : Space} (hs : 0 < s)
    (hb : sim a s '' B ⊆ A) : BL B D (pull f a s) := by
  have hdist (u v : Space) : ‖sim a s u - sim a s v‖ = s*‖u-v‖ := by
    rw [←dist_eq_norm, sim_dist _ _ _ hs.le, dist_eq_norm]
  constructor
  · intro u hu v hv
    have hh := h.lo (hb (Set.mem_image_of_mem _ hu)) (hb (Set.mem_image_of_mem _ hv))
    rw [hdist] at hh
    rw [pull,pull,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      le_inv_mul_iff₀ hs]
    exact hh
  intro u hu v hv
  have hh := h.hi (hb (Set.mem_image_of_mem _ hu)) (hb (Set.mem_image_of_mem _ hv))
  rw [hdist,mul_left_comm D] at hh
  rw [pull,pull,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_le_iff₀ hs]
  exact hh

theorem child (h : BL A D f) (P : Piece) (hb : P.base ⊆ A) (ha : P.body ⊆ A) :
    BL (plate P.W P.H ∪ P.A) D (pull f P.a P.s) := by
  apply h.scaled P.pos
  rw [Set.image_union]
  exact Set.union_subset hb ha

omit [InnerProductSpace ℝ Y] in
theorem promoted (h : BL A D f) (t : Grid n) (q : Supply)
    (hb : plate t.W t.H ⊆ A) (hs : t.bars q ⊆ A) :
    TestData t D (pano f) (shifts q f) := by
  have row (b : Bool) (c : Fin n) (j : Fin t.J) {x : ℝ} (hx : x ∈ Icc 0 t.W) :=
    hs (t.row_mem q b j c hx (Set.left_mem_Icc.mpr (by linarith)))
  have col (b : Bool) (c : Fin n) (i : Fin t.X) {x y : ℝ}
      (hx : x ∈ Icc (t.xc i c) (t.xc i c+t.V)) (hy : y ∈ Icc 0 t.H) :=
    hs (t.col_mem q b i c hx hy)
  refine ⟨h.panel hb,?_,?_,?_,?_,fun _ _ => rfl,?_⟩
  · intro j c b x hx x' hx'
    have hh := h.hi (row b c j hx) (row b c j hx')
    rw [add_sub_add_left_eq_sub,pt_hor] at hh
    exact hh
  · intro i c b x hx y hy y' hy'
    have hh := h.hi (col b c i hx hy) (col b c i hx hy')
    rw [add_sub_add_left_eq_sub,pt_ver] at hh
    exact hh
  · intro j c b x hx
    have hh := h.hi (row b c j hx) (hb (pt_plate hx (t.ymem j c)))
    rw [add_sub_cancel_right,liftVec,norm_axis,mul_one] at hh
    exact hh
  · intro i c b x hx y hy
    have hx' : x ∈ Icc 0 t.W :=
      ⟨(t.xstrip i c).1.trans hx.1,hx.2.trans (t.xstrip i c).2⟩
    have hh := h.hi (col b c i hx hy) (hb (pt_plate hx' hy))
    rw [add_sub_cancel_right,liftVec,norm_axis,mul_one] at hh
    exact hh
  · intro i j c c' hne x hx
    have hx' : x ∈ Icc 0 t.W :=
      ⟨(t.xstrip i c').1.trans hx.1,hx.2.trans (t.xstrip i c').2⟩
    have hh := h.lo (row true c j hx') (col true c' i hx (t.ymem j c))
    refine le_trans ?_ hh
    rw [add_sub_add_right_eq_sub,liftVec,liftVec]
    have hl := coord_sub_le (axis (label q true c)) (axis (label q true c'))
      (label q true c+2)
    rw [axis_tail,axis_off (label_sep q hne),sub_zero,abs_one] at hl
    exact hl

end BL
end Maps

section Realize
variable {n : ℕ} {D : ℝ}

namespace Scheme
variable (p : Scheme n D)

/-- A geometric realization must work with any supply of normal coordinates,
using the same law for all copies. -/
def Realized (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (j d : ℕ) (μ : Sample) : Prop :=
  ∀ q : Supply, ∃ A : Set Space, Tower (p.t j).W (p.t j).H (p.t j).V q A ∧
    ∀ f : Space → Y, BL (plate (p.t j).W (p.t j).H ∪ A) D f →
      p.Bound j d (pano f) μ

def idx (j : ℕ) (k : (p.t (j+1)).Slot) : ℕ :=
  Sum.elim (fun _ => p.m) (fun _ => j) k.2

def sampleAt (j : ℕ) (k : (p.t (j+1)).Slot) (ν μ : Sample) : Sample :=
  Sum.elim (fun _ => ν) (fun _ => μ) k.2

def sc (j : ℕ) (k : (p.t (j+1)).Slot) : ℝ :=
  Sum.elim (fun _ => p.sh (j+1)) (fun _ => p.sv j) k.2

theorem sc_pos (j : ℕ) (k : (p.t (j+1)).Slot) : 0 < p.sc j k := by
  rcases k with ⟨b,h|v⟩
  · exact p.sh_pos _
  · exact p.sv_pos _

theorem sc_le (j : ℕ) (k : (p.t (j+1)).Slot) :
    p.sc j k ≤ (p.t (j+1)).h := by
  rcases k with ⟨b,h|v⟩
  · exact p.sh_le _
  · exact p.sv_le _

theorem assemble {j d : ℕ} (hj : j < p.m) (q : Supply) {ν μ : Sample}
    (rh : p.Realized Y p.m d ν) (rv : p.Realized Y j d μ) :
    ∃ F : (p.t (j+1)).Slot → Piece, Fits (p.t (j+1)) q F ∧
      ∀ f : Space → Y, BL (attach ((p.t (j+1)).bars q) F) D f →
        ∀ k, p.Bound (p.idx j k) d
          (pano (pull f ((p.t (j+1)).slotOrigin q k) (p.sc j k))) (p.sampleAt j k ν μ) := by
  let t := p.t (j+1)
  have each (k : t.Slot) := show p.Realized Y (p.idx j k) d (p.sampleAt j k ν μ) from by
    rcases k with ⟨b,h|v⟩
    · exact rh
    · exact rv
  choose A good prop using fun k => each k (t.sub q k)
  let F : t.Slot → Piece := fun k => {
    a := t.slotOrigin q k
    s := p.sc j k
    W := (p.t (p.idx j k)).W
    H := (p.t (p.idx j k)).H
    V := (p.t (p.idx j k)).V
    q := t.sub q k
    A := A k
    pos := p.sc_pos j k
    good := good k }
  have fit : Fits t q F := by
    refine ⟨fun _ => rfl,fun _ => rfl,?_,?_,fun k => (p.sc_le j k).trans (p.fine _),?_⟩
    · rintro ⟨b,⟨a,c,i,l⟩|⟨i,c,a,u⟩⟩
      · exact (p.sh_width (j+1)).le
      · exact (p.width j).le
    · rintro ⟨b,⟨a,c,i,l⟩|⟨i,c,a,u⟩⟩
      · exact p.sh_height (j+1)
      · exact (p.sv_height j).le
    intro k
    have hi : p.idx j k ≤ p.m := by
      rcases k with ⟨b,h|v⟩
      · exact le_rfl
      · exact hj.le
    have hp : 0 ≤ 1+64*(p.t (p.idx j k)).V := by linarith [(p.t (p.idx j k)).hv]
    exact (mul_le_mul_of_nonneg_right (p.sc_le j k) hp).trans (p.thin _ _ hi)
  refine ⟨F,fit,fun f hf k => ?_⟩
  exact prop k _ (hf.child (F k) ((fit.base_mem k).trans (attach_left _ _)) (attach_right _ _ k))

theorem realizes [NeZero n] (pack : NoPack Y D n) (d j : ℕ) (hj : j ≤ p.m) :
    ∃ μ : Sample, μ.within (p.t j).W ∧ p.Realized Y j d μ := by
  induction d generalizing j with
  | zero =>
    refine ⟨originLaw, origin_within (p.t j).hw.le, fun q =>
      ⟨∅,tower_empty ..,fun f hf => p.base j _ _ (hf.panel Set.subset_union_left)⟩⟩
  | succ d ih =>
    cases j with
    | zero =>
      refine ⟨originLaw, origin_within (p.t 0).hw.le, fun q =>
        ⟨∅,tower_empty ..,fun f hf => p.bottom _ _ _ (hf.panel Set.subset_union_left)
          (origin_within (p.t 0).hw.le)⟩⟩
    | succ j =>
      obtain ⟨ν,_,rh⟩ := ih p.m le_rfl
      obtain ⟨μ,hμ,rv⟩ := ih j (Nat.le_of_succ_le hj)
      refine ⟨p.law j μ,p.law_within _ hμ,fun q => ?_⟩
      obtain ⟨F,fit,prop⟩ := p.assemble hj q rh rv
      refine ⟨_,fit.grow,fun f hf => ?_⟩
      have pr := prop f (hf.restrict Set.subset_union_right)
      have data := hf.promoted (p.t (j+1)) q Set.subset_union_left
        ((attach_left _ F).trans Set.subset_union_right)
      refine p.step (ν:=ν) pack hj hμ data ?_ ?_
      · intro b c a i l
        have hh := pr (b,.inl (a,c,i,l))
        rw [Grid.slotOrigin,pano_pull] at hh
        exact hh
      · intro b c i a u
        have hv := pr (b,.inr (i,c,a,u))
        rw [Grid.slotOrigin,pano_pull] at hv
        exact hv

end Scheme

/-- The finite obstruction. The constants for geometry are uniform even as
the target and distortion, and therefore the depth, grow. -/
theorem finite_obstruction (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [ProperSpace Y] (hd : 1 ≤ D) (q : Supply) :
    ∃ W H V : ℝ, ∃ A : Set Space, 1 ≤ H ∧ H ≤ W ∧ Tower W H V q A ∧
      ∀ f : Space → Y, ¬BL (plate W H ∪ A) D f := by
  obtain ⟨n,hn,pack⟩ := exists_noPack Y D
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  obtain ⟨p⟩ := exists_scheme n hd
  obtain ⟨d,h⟩ := p.exhaust (Y:=Y)
  obtain ⟨μ,_,hr⟩ := p.realizes pack d p.m le_rfl
  obtain ⟨A,ha,hf⟩ := hr q
  exact ⟨_,_,_,A,(p.t p.m).hh,p.wide _,ha,fun f hb => h _ _ (hf f hb)⟩

end Realize

end FlatDisks
