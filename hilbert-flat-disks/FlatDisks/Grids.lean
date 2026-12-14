module

public import FlatDisks.Geometry
public import FlatDisks.Stretch

/-!
# Sparse translated grids

Each colored bar occupies the beginning of a grid band. Its child slots
tile that bar. Horizontal and vertical slots are budgeted separately,
so their planar projections may overlap. Infinite disjoint coordinate
supplies detect which children a point can belong to.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The compact sets making up a grid. A slot is the footprint available
for one child. The child's base may be shorter than the slot. -/
structure Rect where
  x : ℝ
  y : ℝ
  w : ℝ
  h : ℝ

def Rect.mass (b : Rect) (z : Space) (r : ℝ) : ℝ := patch b.x b.y b.w b.h z r

section Layout
variable {n : ℕ}
namespace Grid
variable (t : Grid n)

abbrev Bar := Bool × ((Fin t.J × Fin n) ⊕ (Fin t.X × Fin n))
abbrev Slot := Bool × ((Fin t.J × Fin n × Fin t.X × Fin t.L) ⊕
    (Fin t.X × Fin n × Fin t.J × Fin t.M))

def strip : t.Bar → Rect
  | (_, .inl (j,c)) => ⟨0,t.yc j c,t.W,1⟩
  | (_, .inr (i,c)) => ⟨t.xc i c,0,t.V,t.H⟩

def room : t.Slot → Rect
  | (_, .inl (j,c,i,l)) => ⟨t.xf i l,t.yc j c,t.h,1⟩
  | (_, .inr (i,c,j,m)) => ⟨t.xc i c,t.yf j m,t.V,t.h⟩

def parentBar : t.Slot → t.Bar
  | (b, .inl (j,c,_,_)) => (b,.inl (j,c))
  | (b, .inr (i,c,_,_)) => (b,.inr (i,c))

def color : t.Bar → Fin n
  | (_, .inl (_,c)) => c
  | (_, .inr (_,c)) => c

theorem w1 : 1 ≤ t.W :=
  (one_le_mul_of_one_le_of_one_le t.hp t.hv).trans
    (by linarith [(t.xbounds 0).1,(t.xbounds 0).2])

theorem strip_size (b : t.Bar) :
    1 ≤ (t.strip b).w ∧ 1 ≤ (t.strip b).h := by
  rcases b with ⟨_,⟨j,c⟩|⟨i,c⟩⟩
  · exact ⟨t.w1,le_rfl⟩
  · exact ⟨t.hv,t.hh⟩

theorem strip_bound (b : t.Bar) :
    0 ≤ (t.strip b).x ∧ (t.strip b).x+(t.strip b).w ≤ t.W ∧
    0 ≤ (t.strip b).y ∧ (t.strip b).y+(t.strip b).h ≤ t.H := by
  rcases b with ⟨_,⟨j,c⟩|⟨i,c⟩⟩
  · exact ⟨le_rfl,(zero_add t.W).le,t.ystrip j c⟩
  · exact ⟨(t.xstrip i c).1,(t.xstrip i c).2,le_rfl,(zero_add t.H).le⟩

theorem room_bound (k : t.Slot) :
    (t.strip (t.parentBar k)).x ≤ (t.room k).x ∧
    (t.room k).x+(t.room k).w ≤ (t.strip (t.parentBar k)).x+(t.strip (t.parentBar k)).w ∧
    (t.strip (t.parentBar k)).y ≤ (t.room k).y ∧
    (t.room k).y+(t.room k).h ≤ (t.strip (t.parentBar k)).y+(t.strip (t.parentBar k)).h := by
  rcases k with ⟨_,⟨j,c,i,l⟩|⟨i,c,j,m⟩⟩
  · exact ⟨(t.xmesh i l).1,(t.xmesh i l).2.trans (zero_add t.W).symm.le,le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl,(t.ymesh j m).1,(t.ymesh j m).2.trans (zero_add t.H).symm.le⟩

def barMass (z : Space) (r : ℝ) : ℝ := ∑ i, (t.strip i).mass z r

theorem barMass_eq (z : Space) (r : ℝ) :
    t.barMass z r = 2 * ((clip 0 t.W (coord z 0) r) *
        (∑ j, ∑ c, clip (t.yc j c) 1 (coord z 1) r) +
      (∑ i, ∑ c, clip (t.xc i c) t.V (coord z 0) r) * clip 0 t.H (coord z 1) r) := by
  unfold barMass
  rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,strip,Rect.mass,patch,
    Finset.mul_sum,Finset.sum_mul]

theorem xpartition (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i, clip (t.xb i) (t.P*t.V) z r) = clip 0 t.W z r := by
  simpa only [xb,zero_add] using clip_tiles 0 z t.pvp.le hr t.cols

theorem ypartition (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j, clip (t.yb j) t.P z r) = clip 0 t.H z r := by
  simpa only [yb,zero_add] using clip_tiles 0 z t.pp.le hr t.rows

theorem xgrid (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i, ∑ l, clip (t.xf i l) t.h z r) = clip 0 t.W z r := by
  rw [←t.xpartition _ hr]
  exact Finset.sum_congr rfl fun i _ => clip_tiles _ _ t.hs.le hr t.xtile

theorem ygrid (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j, ∑ m, clip (t.yf j m) t.h z r) = clip 0 t.H z r := by
  rw [←t.ypartition _ hr]
  exact Finset.sum_congr rfl fun j _ => clip_tiles _ _ t.hs.le hr t.ytile

theorem roomMass_eq (z : Space) {r : ℝ} (hr : 0 ≤ r) :
    (∑ k, (t.room k).mass z r) = t.barMass z r := by
  unfold barMass
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,room,strip,Rect.mass,patch]
  simp_rw [←Finset.sum_mul,←Finset.mul_sum, t.xgrid _ hr,t.ygrid _ hr]
  simp_rw [← Finset.sum_mul]

theorem xbands (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i, ∑ c, clip (t.xc i c) (64*t.V) z r) = clip 0 t.W z r := by
  rw [←t.xpartition _ hr]
  exact Finset.sum_congr rfl fun i _ => clip_tiles _ _ (by linarith [t.hv]) hr
    (show t.P*t.V = n*(64*t.V) by rw [t.period,mul_assoc])

theorem ybands (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j, ∑ c, clip (t.yc j c) 64 z r) = clip 0 t.H z r := by
  rw [←t.ypartition _ hr]
  exact Finset.sum_congr rfl fun j _ => clip_tiles _ _ (by norm_num) hr t.period

theorem barMass_small (z : Space) {r : ℝ} (hr : 0 ≤ r) :
    t.barMass z r ≤ 4 * patch 0 0 t.W t.H z r := by
  have h1 : (∑ j, ∑ c, clip (t.yc j c) 1 (coord z 1) r) ≤ clip 0 t.H (coord z 1) r := by
    rw [←t.ybands _ hr]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => clip_mono _ _ (by norm_num) le_rfl
  have h2 : (∑ i, ∑ c, clip (t.xc i c) t.V (coord z 0) r) ≤ clip 0 t.W (coord z 0) r := by
    rw [←t.xbands _ hr]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => clip_mono _ _ (by linarith [t.hv]) le_rfl
  rw [barMass_eq,patch]
  linarith only [mul_le_mul_of_nonneg_left h1 (clip_nonneg 0 t.W (coord z 0) r),
    mul_le_mul_of_nonneg_right h2 (clip_nonneg 0 t.H (coord z 1) r)]

theorem barMass_sparse (z : Space) {r : ℝ} (hr : 0 ≤ r) :
    5*t.barMass z r ≤ patch 0 0 t.W t.H z (r+64*t.V) := by
  let R := r+64*t.V
  have hR : r ≤ R := by unfold R; linarith [t.hv]
  have hR' : 0 ≤ R := hr.trans hR
  have h1 : 64*(∑ j, ∑ c, clip (t.yc j c) 1 (coord z 1) r) ≤ clip 0 t.H (coord z 1) R := by
    rw [←t.ybands _ hR']
    simp only [Finset.mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun c _ => ?_
    refine (clip_band _ _ _ (show (0:ℝ)≤1 by norm_num)).trans (clip_mono _ _ ?_ ?_)
    · norm_num
    · unfold R; linarith [t.hv]
  have h2 : 64*(∑ i, ∑ c, clip (t.xc i c) t.V (coord z 0) r) ≤ clip 0 t.W (coord z 0) R := by
    rw [←t.xbands _ hR']
    simp only [Finset.mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => clip_band _ _ _ t.vp.le
  have h3 := mul_le_mul (clip_mono 0 (coord z 0) (le_refl t.W) hR) h1
    (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => clip_nonneg ..))))
    (clip_nonneg ..)
  have h4 := mul_le_mul h2 (clip_mono 0 (coord z 1) (le_refl t.H) hR)
    (clip_nonneg ..) (clip_nonneg ..)
  have h5 := patch_nonneg 0 0 t.W t.H z R
  rw [barMass_eq]
  unfold patch at h5 ⊢
  linarith only [h3,h4,h5]

end Grid
end Layout

def branch {ι : Type} [Encodable ι] (q : Supply) (i : ι) : Supply where
  toFun k := q (Nat.pair (Encodable.encode i) k)
  inj' := fun _ _ h => (Nat.pair_eq_pair.mp (q.injective h)).2

theorem branch_sep {ι : Type} [Encodable ι] (q : Supply) {i j : ι} (h : i ≠ j) :
    Disjoint (Set.range (branch q i)) (Set.range (branch q j)) := by
  apply Set.disjoint_range_iff.mpr
  intro a b hab
  exact h (Encodable.encode_injective (Nat.pair_eq_pair.mp (q.injective hab)).1)

theorem branch_sub {ι : Type} [Encodable ι] (q : Supply) (i : ι) :
    Set.range (branch q i) ⊆ Set.range q := by
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl⟩

section Labels
variable {n : ℕ}

def label (q : Supply) (b : Bool) (c : Fin n) : ℕ :=
  branch q false (if b then c.val+1 else 0)
def liftVec (q : Supply) (b : Bool) (c : Fin n) : Space := axis (label q b c)

theorem label_sep (q : Supply) {c c' : Fin n} (h : c ≠ c') :
    label q true c ≠ label q true c' := by
  intro e
  simp only [label, ite_true] at e
  exact h (Fin.ext (Nat.succ.inj ((branch q false).injective e)))

namespace Grid
variable (t : Grid n) (q : Supply)

def sub (k : t.Slot) : Supply := branch (branch q true) k
def barID (b : t.Bar) : ℕ := label q b.1 (t.color b)
def barOrigin (b : t.Bar) : Space :=
  axis (t.barID q b) + pt (t.strip b).x (t.strip b).y
def barSet (b : t.Bar) : Set Space := sheet (t.barOrigin q b) (t.strip b).w (t.strip b).h
def bars : Set Space := ⋃ b, t.barSet q b
def slotOrigin (k : t.Slot) : Space :=
  axis (t.barID q (t.parentBar k)) + pt (t.room k).x (t.room k).y

theorem sub_sub (k : t.Slot) : Set.range (t.sub q k) ⊆ Set.range q :=
  (branch_sub _ _).trans (branch_sub _ _)

theorem bar_label (b : t.Bar) : t.barID q b ∈ Set.range q :=
  branch_sub q false (⟨_,rfl⟩)

theorem label_out (b : t.Bar) (k : t.Slot) : t.barID q b ∉ Set.range (t.sub q k) :=
  fun h => Set.disjoint_left.mp (branch_sep q (show false ≠ true by decide))
    (show t.barID q b ∈ Set.range (branch q false) from ⟨_,rfl⟩)
    (branch_sub (branch q true) k h)

@[simp] theorem barOrigin_x (b : t.Bar) : coord (t.barOrigin q b) 0 = (t.strip b).x := by
  simp [barOrigin]

@[simp] theorem barOrigin_y (b : t.Bar) : coord (t.barOrigin q b) 1 = (t.strip b).y := by
  simp [barOrigin]

@[simp] theorem slotOrigin_x (k : t.Slot) : coord (t.slotOrigin q k) 0 = (t.room k).x := by
  simp [slotOrigin]

@[simp] theorem slotOrigin_y (k : t.Slot) : coord (t.slotOrigin q k) 1 = (t.room k).y := by
  simp [slotOrigin]

theorem compact_bars : IsCompact (t.bars q) := isCompact_iUnion fun _ => compact_sheet ..

theorem bar_mem {b : t.Bar} {u : Space} (hu : u ∈ t.barSet q b) :
    u = axis (t.barID q b) + pt (coord u 0) (coord u 1) ∧
      coord u 0 ∈ Icc 0 t.W ∧ coord u 1 ∈ Icc 0 t.H := by
  obtain ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩ := hu
  simp only [barOrigin,coord_add,axis_x,axis_y,pt_x,pt_y,zero_add]
  obtain ⟨h1,h2,h3,h4⟩ := t.strip_bound b
  refine ⟨by rw [pt_add,add_assoc],⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [hx.1,hx.2,hy.1,hy.2]

theorem bar_token {u : Space} {b : t.Bar} (hu : u ∈ t.barSet q b) (i : ℕ) :
    coord u (i+2) = coord (axis (t.barID q b)) (i+2) := by
  nth_rw 1 [(t.bar_mem q hu).1]
  rw [coord_add,pt_tail,add_zero]

theorem bar_tail {u : Space} {b : t.Bar} (hu : u ∈ t.barSet q b) :
    dist u (pt (coord u 0) (coord u 1)) = 1 := by
  rw [dist_eq_norm]
  nth_rw 1 [(t.bar_mem q hu).1]
  rw [add_sub_cancel_right,norm_axis]

theorem bar_area (z : Space) (r : ℝ) :
    Area (t.bars q ∩ box z r) (4*t.barMass z r) := by
  rw [bars,Set.iUnion_inter,barMass,Finset.mul_sum]
  apply Area.finite
  intro b
  have h := sheet_area (t.barOrigin q b) z (t.strip b).w (t.strip b).h r
  rw [barOrigin_x,barOrigin_y] at h
  exact h

theorem bars_ball (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (t.bars q ∩ Metric.closedBall z r) (64*r^2) := by
  apply ((t.bar_area q z r).mono (Set.inter_subset_inter_right _ (ball_box z r))).increase
  linarith only [t.barMass_small z hr.le,patch_window 0 0 t.W t.H z hr.le]

theorem row_mem (b : Bool) (j : Fin t.J) (c : Fin n) {x y : ℝ}
    (hx : x ∈ Icc 0 t.W) (hy : y ∈ Icc (t.yc j c) (t.yc j c+1)) :
    liftVec q b c + pt x y ∈ t.bars q := by
  apply Set.mem_iUnion.mpr
  refine ⟨(b,.inl (j,c)),?_⟩
  change _ ∈ sheet (liftVec q b c + pt 0 (t.yc j c)) t.W 1
  have h := pt_sheet (liftVec q b c + pt 0 (t.yc j c)) hx
    (show y-t.yc j c ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  rwa [add_assoc,←pt_add,zero_add,add_sub_cancel] at h

theorem col_mem (b : Bool) (i : Fin t.X) (c : Fin n) {x y : ℝ}
    (hx : x ∈ Icc (t.xc i c) (t.xc i c+t.V)) (hy : y ∈ Icc 0 t.H) :
    liftVec q b c + pt x y ∈ t.bars q := by
  apply Set.mem_iUnion.mpr
  refine ⟨(b,.inr (i,c)),?_⟩
  change _ ∈ sheet (liftVec q b c + pt (t.xc i c) 0) t.V t.H
  have h := pt_sheet (liftVec q b c + pt (t.xc i c) 0)
    (show x-t.xc i c ∈ Icc 0 t.V from ⟨by linarith [hx.1],by linarith [hx.2]⟩) hy
  rwa [add_assoc,←pt_add,zero_add,add_sub_cancel] at h

end Grid
end Labels

section Assembly
variable {n : ℕ} {t : Grid n} {q : Supply} {F : t.Slot → Piece}

/-- Data checked when inserting children into the grid. -/
structure Fits (t : Grid n) (q : Supply) (F : t.Slot → Piece) : Prop where
  loc : ∀ i, (F i).a = t.slotOrigin q i
  supp : ∀ i, (F i).q = t.sub q i
  width : ∀ i, (F i).s * (F i).W ≤ (t.room i).w
  height : ∀ i, (F i).s * (F i).H ≤ (t.room i).h
  small : ∀ i, (F i).s ≤ 1/100
  thin : ∀ i, (F i).s * (1 + 64*(F i).V) ≤ 1

namespace Fits

theorem base (h : Fits t q F) (k : t.Slot) : (F k).base ⊆ t.barSet q (t.parentBar k) := by
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
  rw [h.loc,Grid.slotOrigin,sim_pt]
  let b := t.parentBar k
  have hs := (F k).pos.le
  obtain ⟨hl,hu,hl',hu'⟩ := t.room_bound k
  have x' : (t.room k).x+(F k).s*x-(t.strip b).x ∈ Icc 0 (t.strip b).w := by
    unfold b
    exact ⟨by linarith [mul_nonneg hs hx.1],by linarith [mul_le_mul_of_nonneg_left hx.2 hs,h.width k]⟩
  have y' : (t.room k).y+(F k).s*y-(t.strip b).y ∈ Icc 0 (t.strip b).h := by
    unfold b
    exact ⟨by linarith [mul_nonneg hs hy.1],by linarith [mul_le_mul_of_nonneg_left hy.2 hs,h.height k]⟩
  have m := pt_sheet (t.barOrigin q b) x' y'
  rw [Grid.barOrigin,add_assoc,←pt_add,add_sub_cancel,add_sub_cancel] at m
  exact m

theorem base_mem (h : Fits t q F) (k : t.Slot) : (F k).base ⊆ t.bars q :=
  (h.base k).trans (Set.subset_iUnion _ (t.parentBar k))

theorem mass (h : Fits t q F) (z : Space) (k : t.Slot) {r r' : ℝ} (hr : r ≤ r') :
    (F k).mass z r ≤ (t.room k).mass z r' := by
  rw [Piece.mass,h.loc,Grid.slotOrigin_x,Grid.slotOrigin_y]
  exact patch_mono _ _ _ (h.width k) (h.height k) hr

theorem forest (h : Fits t q F) : Forest (t.bars q) F := by
  refine ⟨?_,?_,?_,?_,fun z _ hr => t.bars_ball q z hr⟩
  · intro i j hij
    rw [h.supp,h.supp]
    exact branch_sep _ hij
  · intro i j k hk
    rw [h.supp] at hk
    rw [h.loc,Grid.slotOrigin,coord_add,pt_tail,add_zero]
    exact axis_off (fun he => t.label_out q _ i (he ▸ hk))
  · intro i k hk u hu
    rw [h.supp] at hk
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    rw [t.bar_token q hb]
    exact axis_off (fun he => t.label_out q b i (he ▸ hk))
  · intro z r hr s
    refine (sum_le_sum fun i _ => h.mass z i (le_refl r)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (f:=fun i => (t.room i).mass z r) (Finset.subset_univ s)
      (fun i _ _ => patch_nonneg ..)).trans ?_
    rw [t.roomMass_eq _ hr.le]
    exact (t.barMass_small _ hr.le).trans (mul_le_mul_of_nonneg_left
      (patch_window _ _ _ _ _ hr.le) (by norm_num))

theorem onBar (h : Fits t q F) {u : Space} (hu : u ∈ attach (t.bars q) F) :
    ∃ b, ∃ v ∈ t.barSet q b, coord v 0 = coord u 0 ∧ coord v 1 = coord u 1 ∧
      dist u v ≤ 1 ∧ coord u (t.barID q b + 2) = 1 := by
  rcases hu with hu|hu
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    exact ⟨b,u,hb,rfl,rfl, by simp, (t.bar_token q hb _).trans (axis_tail _)⟩
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hu
  obtain ⟨v,hv,hx,hy,hd⟩ := (F k).down hk
  refine ⟨t.parentBar k,v,h.base k hv,hx,hy,by linarith [h.small k],?_⟩
  have hm : t.barID q (t.parentBar k) ∉ Set.range (F k).q := by
    rw [h.supp]
    exact t.label_out q _ k
  rw [(F k).off hk hm,h.loc,Grid.slotOrigin,coord_add,pt_tail,axis_tail,add_zero]

theorem supported (h : Fits t q F) {u : Space} (hu : u ∈ attach (t.bars q) F)
    (k : ℕ) (hk : k ∉ Set.range q) : coord u (k+2) = 0 := by
  have hn (b : t.Bar) : k ≠ t.barID q b := fun he => hk (he.symm ▸ t.bar_label q b)
  rcases hu with hu|hu
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    rw [t.bar_token q hb]
    exact axis_off (hn b)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
  have ho : k ∉ Set.range (F i).q := by
    rw [h.supp]
    exact fun h' => hk (t.sub_sub q _ h')
  rw [(F i).off hi ho,h.loc,Grid.slotOrigin,coord_add,pt_tail,add_zero]
  exact axis_off (hn _)

theorem disk (h : Fits t q F) {u : Space} (hu : u ∈ attach (t.bars q) F)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 10) : Disk (attach (t.bars q) F) u r := by
  have disk_bar {b : t.Bar} {v : Space} (hv : v ∈ t.barSet q b) (hd : dist v u ≤ r/2) :
      Disk (attach (t.bars q) F) u r := by
    have hb : t.barSet q b ⊆ attach (t.bars q) F :=
      (Set.subset_iUnion (t.barSet q) b).trans (attach_left ..)
    exact sheet_disk hv hb hd hr (by linarith [(t.strip_size b).1])
      (by linarith [(t.strip_size b).2])
  rcases hu with hu|hu
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    exact disk_bar hb (by rw [dist_self]; positivity)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
  rcases le_or_gt r (10*(F i).s) with h'|h'
  · exact ((F i).disk hi hr h').mono (attach_right _ _ i)
  obtain ⟨v,hv,hd⟩ := (F i).near hi
  exact disk_bar (h.base i hv) (by rw [dist_comm];linarith)

theorem budget (h : Fits t q F) (z : Space) {r : ℝ} (hr : 0 < r) :
    Area (attach (t.bars q) F ∩ box z r) (5*t.barMass z (r+1)) := by
  have small : Area ((⋃ i, (F i).body) ∩ box z r) (t.barMass z (r+1)) := by
    rw [Set.iUnion_inter,←t.roomMass_eq z (by linarith : 0 ≤ r+1)]
    exact Area.finite fun i => ((F i).sparse z hr).increase
      (h.mass _ i (by linarith [h.thin i]))
  have mono : t.barMass z r ≤ t.barMass z (r+1) :=
    sum_le_sum fun i _ => patch_mono _ _ _ le_rfl le_rfl (by linarith)
  rw [attach, Set.union_inter_distrib_right]
  exact ((t.bar_area q z r).union small).increase (by linarith)

theorem grow (h : Fits t q F) : Tower t.W t.H t.V q (attach (t.bars q) F) := by
  refine ⟨(t.compact_bars q).union (isCompact_iUnion fun i => (F i).compact),?_,?_,
    fun _ hu => h.supported hu,?_, fun _ hu _ => h.disk hu,
    fun z _ hr => h.forest.localBound z hr,?_,?_⟩
  · intro u hu
    obtain ⟨b,v,hv,hx,hy,_⟩ := h.onBar hu
    rw [← hx,←hy]
    exact (t.bar_mem q hv).2
  · intro u hu
    obtain ⟨b,v,hv,hx,hy,hd,_⟩ := h.onBar hu
    rw [←hx,←hy]
    exact (dist_triangle _ v _).trans (by linarith [t.bar_tail q hv])
  · intro u hu
    obtain ⟨b,_,_,_,_,_,he⟩ := h.onBar hu
    exact ⟨_, t.bar_label q b, he⟩
  · intro z r hr
    exact (h.budget z hr).increase (by
      linarith only [t.barMass_small z (by linarith : 0 ≤ r+1)])
  · intro z r hr
    rw [←add_assoc]
    exact (h.budget z hr).increase (t.barMass_sparse _ (by linarith))

end Fits
end Assembly

end FlatDisks
