import IUShear

/-! Transfer sheet displacements between adjacent columns using smooth shears.
All identities are on closed inner kernels, without assuming that q divides the row count. -/
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace ToralAbC

theorem Respects.integer {a : Angle} {h : Lift} (hc : Respects a h) (z : ℤ) :
    Function.Commute h.up (shift ((z:ℝ) / a.q)) := by
  have aux (p : ℕ) : Function.Commute h.up (shift ((p : ℝ)/a.q)) := by
    induction p with
    | zero => intro x; simp [shift, show ((0,0) : V) = 0 from rfl]
    | succ p ih =>
      intro x
      rw [Nat.cast_succ,add_div,add_comm,shift_add,hc _,ih _,shift_add]
  cases z with
  | ofNat n => simpa using aux n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_div]
    intro x
    apply (rotation ((n+1:ℕ)/ (a.q:ℝ))).left.injective
    change shift ((n+1:ℕ)/ (a.q:ℝ)) (h.up (shift _ x)) =
      shift ((n+1:ℕ)/ (a.q:ℝ)) (shift _ (h.up x))
    rw [← aux (n+1) _,← shift_add,← shift_add,add_neg_cancel]
    simp [shift,show ((0,0) : V) = 0 from rfl]

theorem Respects.comp {a : Angle} {g h : Lift} (hg : Respects a g) (hh : Respects a h) :
    Respects a (g.comp h) := by
  intro x
  change g.up (h.up (shift _ x)) = shift _ (g.up (h.up x))
  rw [hh _,hg _]

theorem Respects.symm {a : Angle} {g : Lift} (hg : Respects a g) : Respects a g.symm := by
  intro x
  apply g.left.injective
  change g.up (g.rev (shift _ x)) = g.up (shift _ (g.rev x))
  rw [g.right,hg _,g.right]

theorem Core.translate {ε x : ℝ} {i : ℤ} (hx : Core ε i x) (z : ℤ) :
    Core ε (i+z) (x+z) := by
  unfold Core at *
  rw [Int.cast_add]
  constructor <;> linarith

structure Grid where
  a : Angle
  k : Pos
  s : Pos
  ε : ℝ
  pos : 0 < ε

namespace Grid
variable (G : Grid)
def width := (G.k.val:ℝ) * G.a.q
theorem width_pos : 0 < G.width := mul_pos (Nat.cast_pos.mpr G.k.property) (Nat.cast_pos.mpr G.a.pos)
def cell (i j : ℤ) (x : V) :=
  Core G.ε i (G.width * x.1) ∧ Core G.ε j ((G.s.val:ℝ) * x.2)

/-- A smooth lift enforcing an integer number of sheet translations on every cell. -/
def Can (d : ℤ → ℤ → ℤ) : Prop := ∃ h : Lift, Respects G.a h ∧
  ∀ i j x, G.cell i j x → h.up x = shift ((d i j:ℝ) / G.a.q) x

variable {G} {d e : ℤ → ℤ → ℤ}

theorem Can.add (hd : G.Can d) (he : G.Can e) : G.Can (fun i j => d i j + e i j) := by
  obtain ⟨f,hf,F⟩ := hd
  obtain ⟨g,hg,H⟩ := he
  refine ⟨g.comp f,hg.comp hf,?_⟩
  intro i j x hx
  change g.up (f.up x) = _
  rw [F i j x hx,hg.integer _ _,H i j x hx,Int.cast_add,add_div,shift_add]

theorem Can.neg (hd : G.Can d) : G.Can (fun i j => -d i j) := by
  obtain ⟨f,hf,F⟩ := hd
  refine ⟨f.symm,hf.symm,?_⟩
  intro i j x hx
  apply f.left.injective
  change f.up (f.rev x) = _
  rw [f.right,hf.integer _ _,F i j x hx,← shift_add,Int.cast_neg,neg_div,neg_add_cancel]
  simp [shift,show ((0,0) : V) = 0 from rfl]

theorem can_sum {ι : Type} (S : Finset ι) (p : ι → ℤ → ℤ → ℤ) (hp : ∀ r, G.Can (p r)) :
    G.Can (fun i j => ∑ r ∈ S, p r i j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Lift.one,fun _ => rfl,fun _ _ x _ => ?_⟩
    simp [Lift.one,shift,show ((0,0) : V) = 0 from rfl]
  | @insert r S hr ih =>
    simp only [Finset.sum_insert hr]
    exact (hp r).add ih

variable (G)

def rowProfile (b : ℤ → ℤ) (hb : Periodic b (G.s.val:ℤ)) (t : ℝ) : Profile where
  f y := stair G.ε (fun j => b j / t) ((G.s.val:ℝ) * y)
  smooth := (stair_smooth G.pos _).comp (contDiff_const.mul contDiff_id)
  periodic := by
    intro x
    have h : Periodic (fun j => (b j:ℝ) / t) (G.s.val:ℤ) :=
      fun j => by dsimp; rw [hb j]
    dsimp only
    rw [mul_add,mul_one]
    simpa only [Int.cast_natCast] using stair_shift (ε := G.ε) h ((G.s.val:ℝ) * x)

theorem horizontal_comm (p : Profile) : Respects G.a p.horizontal := by
  intro x
  ext <;> simp [Profile.horizontal,Profile.h,shift,add_right_comm]

theorem can_row (b : ℤ → ℤ) (hb : Periodic b (G.s.val:ℤ)) : G.Can (fun _ j => b j) := by
  refine ⟨(G.rowProfile b hb G.a.q).horizontal,G.horizontal_comm _,?_⟩
  intro i j x hx
  change (x.1 + stair G.ε (fun l => (b l:ℝ) / G.a.q) (G.s.val * x.2),x.2) = _
  rw [stair_on G.pos _ hx.2]
  ext <;> simp [shift]

def colProfile (b : ℤ → ℤ) (hb : Periodic b (G.k.val:ℤ)) : Profile where
  f x := stair G.ε (fun i => b i / (G.s.val:ℝ)) (G.width * x)
  smooth := (stair_smooth G.pos _).comp (contDiff_const.mul contDiff_id)
  periodic := by
    intro x
    have h : Periodic (fun i => (b i:ℝ) / G.s.val) ((G.a.q:ℤ) * G.k.val) :=
      fun i => by dsimp; rw [show b (i + (G.a.q:ℤ) * G.k.val) = b i by simpa using hb.int_mul G.a.q i]
    dsimp only
    rw [mul_add,mul_one]
    simpa only [Int.cast_mul,Int.cast_natCast,width,mul_comm (G.a.q:ℝ)]
      using stair_shift (ε := G.ε) h (G.width * x)

theorem vertical_comm (b : ℤ → ℤ) (hb : Periodic b (G.k.val:ℤ)) :
    Respects G.a (G.colProfile b hb).vertical := by
  intro x
  have h : Periodic (fun i => (b i:ℝ)/G.s.val) (G.k.val:ℤ) :=
    fun i => by dsimp; rw [hb i]
  have hq : (G.a.q:ℝ) ≠ 0 := (Nat.cast_pos.mpr G.a.pos).ne'
  have ht : G.width * (x.1 + 1 / G.a.q) = G.width * x.1 + ((G.k.val:ℤ):ℝ) := by
    unfold width
    rw [Int.cast_natCast]
    field_simp
  ext
  · rfl
  · change x.2 + 0 + stair G.ε (fun i => (b i:ℝ) / G.s.val) (G.width * (x.1 + 1 / G.a.q)) =
      (x.2 + stair G.ε (fun i => (b i:ℝ) / G.s.val) (G.width * x.1)) + 0
    rw [add_zero,add_zero,ht,stair_shift h]

theorem Can.pull {G : Grid} (hd : G.Can d) (f : Lift) (hf : Respects G.a f)
    (I J : ℤ → ℤ → ℤ) (h : ∀ i j x, G.cell i j x → G.cell (I i j) (J i j) (f.up x)) :
    G.Can (fun i j => d (I i j) (J i j)) := by
  obtain ⟨g,hg,H⟩ := hd
  refine ⟨f.symm.comp (g.comp f),hf.symm.comp (hg.comp hf),?_⟩
  intro i j x hx
  change f.rev (g.up (f.up x)) = _
  rw [H _ _ _ (h i j x hx)]
  apply f.left.injective
  rw [f.right,hf.integer _ _]

theorem Can.horizontal {G : Grid} (hd : G.Can d) (b : ℤ → ℤ)
    (hb : Periodic b (G.s.val:ℤ)) : G.Can (fun i j => d (i+b j) j) := by
  apply hd.pull (G.rowProfile b hb G.width).horizontal (G.horizontal_comm _)
    (fun i j => i+b j) (fun _ j => j)
  intro i j x hx
  refine ⟨?_,hx.2⟩
  change Core G.ε _ (G.width * (x.1 + stair G.ε (fun l => (b l:ℝ) / G.width) (G.s.val*x.2)))
  rw [stair_on G.pos _ hx.2,mul_add,mul_div_cancel₀ _ G.width_pos.ne']
  exact hx.1.translate _

theorem Can.vertical {G : Grid} (hd : G.Can d) (b : ℤ → ℤ)
    (hb : Periodic b (G.k.val:ℤ)) : G.Can (fun i j => d i (j+b i)) := by
  apply hd.pull (G.colProfile b hb).vertical (G.vertical_comm b hb)
    (fun i _ => i) (fun i j => j+b i)
  intro i j x hx
  refine ⟨hx.1,?_⟩
  have hs : (G.s.val:ℝ) ≠ 0 := (Nat.cast_pos.mpr G.s.property).ne'
  change Core G.ε _ ((G.s.val:ℝ) * (x.2 + stair G.ε (fun l => (b l:ℝ) / G.s.val) (G.width*x.1)))
  rw [stair_on G.pos _ hx.1,mul_add,mul_div_cancel₀ _ hs]
  exact hx.2.translate _

/-- Expose any value depending on the column in a prescribed row. The other rows
will cancel after comparing the map with a conjugate by a translation in that row. -/
theorem expose (hs : 2 ≤ G.s.val) (b : ℤ → ℤ) (r : ℤ) :
    ∃ d, G.Can d ∧ ∀ i j, j % G.s.val = r → d i j = b (i % G.k.val) := by
  let S := Finset.Ico (0:ℤ) (G.k.val:ℤ)
  let B (z j : ℤ) := if j % G.s.val = r then b z else (0:ℤ)
  let w (z i : ℤ) := if i % G.k.val = z then (0:ℤ) else 1
  have hp (z : ℤ) : Periodic (B z) (G.s.val:ℤ) := fun j => by simp only [B,Int.add_emod_right]
  have hw (z : ℤ) : Periodic (w z) (G.k.val:ℤ) := fun i => by simp only [w,Int.add_emod_right]
  have ht (z : ℤ) := (G.can_row (B z) (hp z)).vertical (w z) (hw z)
  refine ⟨_,can_sum S (fun z i j => B z (j+w z i)) ht,?_⟩
  intro i j hj
  have hk : (0:ℤ) < G.k.val := by exact_mod_cast G.k.property
  have hm : i % G.k.val ∈ S :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hk.ne',Int.emod_lt_of_pos _ hk⟩
  have hn : (j+1) % G.s.val ≠ r := by
    intro h
    have h' := Int.sub_emod (j+1) j G.s.val
    rw [h,hj,sub_self,Int.zero_emod,add_sub_cancel_left] at h'
    rw [Int.emod_eq_of_lt (by decide) (by omega)] at h'
    contradiction
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp only [w,ite_true,add_zero,B,hj]
  · intro z _ hz
    simp only [w,ite_eq_right (Ne.symm hz),B,ite_eq_right hn]

theorem row_transfer (hs : 2 ≤ G.s.val) (b : ℤ → ℤ) (r : ℤ) :
    G.Can (fun i j => if j % G.s.val = r then b ((i+1) % G.k.val) - b (i % G.k.val)
      else 0) := by
  obtain ⟨d,hd,hb⟩ := G.expose hs b r
  let u (j : ℤ) := if j % G.s.val = r then (1:ℤ) else 0
  have hu : Periodic u (G.s.val:ℤ) := fun j => by simp only [u,Int.add_emod_right]
  have h := (hd.horizontal u hu).add hd.neg
  convert h using 1
  funext i j
  by_cases hj : j % G.s.val = r
  · simp only [u,ite_eq_left hj,hb _ _ hj,sub_eq_add_neg]
  · simp [u,hj]

theorem transfers (hs : 2 ≤ G.s.val) (b : ℤ → ℤ) :
    G.Can (fun i _ => b ((i+1) % G.k.val) - b (i % G.k.val)) := by
  have H := can_sum (Finset.Ico (0:ℤ) (G.s.val:ℤ)) _ (G.row_transfer hs b)
  convert H using 1
  funext i j
  have h : (0:ℤ) < G.s.val := by omega
  have hm : j % G.s.val ∈ Finset.Ico (0:ℤ) (G.s.val:ℤ) :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩
  simp [hm]

end Grid
end ToralAbC
