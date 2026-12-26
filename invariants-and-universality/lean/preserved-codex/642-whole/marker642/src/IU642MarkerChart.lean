import IU642MarkerFlat

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- A chart has one output cutoff, one input cutoff, and a finite table
of replacement prefixes indexed by input words of a given depth. -/
def width (s : N M) := lo (hi s)
def row (n s : N M) (x : Real M) := padded (look (hi (hi s)) (initial x n))
def chart (n s : N M) (x z : Real M) := splice (row n s x) z (width s)
def costScale (n : N M) := pow2 (S (S n))
def precision (n : N M) := costScale n * 4

def Ready (F : Real M → Real M) (n s : N M) :=
  (∀ x z t, Agree (F (chart n s x z)) (F (chart n s x t)) (lo s)) ∧
  ∀ x y z, Tail (F (chart n s x z)) (F (chart n s y z)) (precision n) (lo s)

theorem scale_pos (n : N M) : 0 < costScale n := llt (zle _) (powGt _)
theorem dscale (a : Num A i) : Num A (fun z => costScale (i z)) := dpow a.s.s
theorem dprecision (a : Num A i) : Num A (fun z => precision (i z)) :=
  dprod (dscale a) (Num.const 4)
theorem dchart {x z : Γ → Real M} (a : Num A i) (b : Num A j) (p : RV A x) (t : RV A z) :
    RV A (fun w => chart (i w) (j w) (x w) (z w)) :=
  dsplice (dpadded (b.hi.hi.look (dinit p a))) t b.hi.lo

theorem chart_dep (n s : N M) (z : Real M) {x y : Real M} (e : Agree x y n) :
    chart n s x z = chart n s y z := by
  unfold chart row; rw [initial_eq e]

theorem splice_id (x y : Real M) {d : N M} (e : Agree x y d) : splice x y d = y := by
  apply Real.by_bit
  intro i; rw [splice_bit]; split
  next h => exact e i h
  next => rfl

theorem nested_splice (x y z : Real M) {a b : N M} (h : a ≤ b) :
    splice (splice x y a) z b = splice x (splice y z b) a := by
  apply Real.by_bit
  intro i
  simp only [splice_bit]
  by_cases k : i < a
  · rw [ite_eq_left k,ite_eq_left (tll k h),ite_eq_left k]
  rw [ite_eq_right k,ite_eq_right k]

theorem chart_tail (n s : N M) (x y z : Real M) {b : N M} (h : width s ≤ b) :
    splice (chart n s x y) z b = chart n s x (splice y z b) := nested_splice _ _ _ h

theorem init_bound (M : Model.{u}) (n : N M) : ∃ l, ∀ x, initial x n < l := by
  apply finiteUniform (P:=fun l x => initial x n < l) _ _ n _ _
  · exact fun a x => (dinit x (Num.const _)).lt a
  · exact fun h _ t => tll t h
  · intro _ _ _ e; rw [initial_eq e]; exact id
  · exact fun x => ⟨_,next _⟩

theorem pack {f : Real M → Real M} (df : MapCode f) (n d m : N M)
    (dep : ∀ x y, Agree x y n → f x = f y) :
    ∃ s, lo s = m ∧ width s = d ∧ ∀ x z, chart n s x z = splice (f x) z d := by
  obtain ⟨l,h⟩ := init_bound M n
  let g := fun w => initial (f (padded w)) d
  have dg : Inside g := graph_exists (dinit (df (dpadded (Num.norm (V.root _)))) (Num.const _))
  refine ⟨cp m (cp d (tab l g)),lo_cp _ _,by simp [width],fun x z => ?_⟩
  simp only [chart,width,row,hi_cp,lo_cp,look_tab dg (h x)]
  unfold g
  rw [← dep x _ (sample x n)]
  exact splice_eq (sample _ _).flip z

theorem choose_input {x y : Real M} {n : N M} (a b : Real M) (e : Agree x y (S n)) :
    (if bit x n = 0 then a else b) = (if bit y n = 0 then a else b) := by
  rw [e n (next _)]

def chooseSide (n : N M) (a b x : Real M) := if bit x n = 0 then a else b

theorem side_code (n : N M) (a b : Real M) : MapCode (chooseSide n a b) := by
  intro Γ A x e
  unfold RV chooseSide
  simp only [apply_ite Real.v]
  exact V.ite ((e.bit.call (Num.const _)).eq (Num.const _)) (V.const _) (V.const _)

variable {F : Real M → Real M}
theorem ready_def (df : MapCode F) (a : Num A i) (b : Num A j) :
    D A (fun z => Ready F (i z) (j z)) := by
  unfold Ready
  apply D.and
  · apply allReals; apply allReals; apply allReals
    have x := (RV.view (V.last A)).up.up
    have y := (RV.view (V.last A.up)).up
    have z := RV.view (V.last A.up.up)
    exact dagree (df (dchart a.up.up.up b.up.up.up x y))
      (df (dchart a.up.up.up b.up.up.up x z)) b.up.up.up.lo
  apply allReals; apply allReals; apply allReals
  have x := (RV.view (V.last A)).up.up
  have y := (RV.view (V.last A.up)).up
  have z := RV.view (V.last A.up.up)
  exact dtail (df (dchart a.up.up.up b.up.up.up x z))
    (df (dchart a.up.up.up b.up.up.up y z)) (dprecision a.up.up.up) b.up.up.up.lo

theorem ready_zero (F : Real M → Real M) : Ready F 0 0 := by
  have g (x z : Real M) : chart 0 0 x z = z := by
    have ez : width (0 : N M) = 0 := by
      have e : cp (0 : N M) 0 = 0 := by simp [cp]
      have k : hi (0 : N M) = 0 := by simpa only [e] using hi_cp (M:=M) 0 0
      rw [width,k,lo_zero]
    apply splice_id; rw [ez]; exact fun i h => (lt0 _ h).elim
  refine ⟨fun x z t i h => (lt0 i (lo_zero ▸ h)).elim,?_⟩
  intro x y z l h
  rw [g,g,bandZero _ _ h (fun _ _ _ => rfl),zero_mul]
  exact zle _

theorem refine_chart (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y → Harm (F x) (F y)) (n b L : N M)
    {G : Real M → Real M} (dg : MapCode G) (dep : ∀ x y, Agree x y n → G x = G y) :
    ∃ t z, L ≤ lo t ∧ Ready F n t ∧ ∀ x, chart n t x (blank M) = splice (G x) z b := by
  obtain ⟨v,k,flat⟩ := stabilize df cf hf b (precision n)
  let m := k + L
  obtain ⟨l,uni⟩ := uniform_map df cf m
  let d := b + (lo v + l)
  have bd : b ≤ d := leP _ _
  have vd : lo v ≤ d := ll (leP _ _) (leQ _ _)
  have ld : l ≤ d := ll (leQ _ _) (leQ _ _)
  let H := fun x => splice (G x) (padded v) b
  have dh : MapCode H := fun a => dsplice (dg a) (RV.const _) (Num.const _)
  obtain ⟨t,a,c,j⟩ := pack dh n d m (fun x y e => by unfold H; rw [dep x y e])
  have eq (x z) : chart n t x z = splice (G x) (splice (padded v) z d) b := by
    rw [j]; exact nested_splice _ _ _ bd
  refine ⟨t,splice (padded v) (blank M) d,by rw [a]; exact leQ _ _,⟨?_,?_⟩,fun x => eq x _⟩
  · intro x z u
    rw [a,j,j]
    exact uni _ _ (((splice_start _ _ _).flip.chain (splice_start _ _ _)).short ld)
  intro x y z
  rw [eq,eq,a]
  exact (flat _ (fits_start v z d vd) (G x) (G y)).later (leP _ _)
end IU823FO.CM642
