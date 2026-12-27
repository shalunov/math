import IU234Limit
import IU234Filler
import IU234Mass

/-! The same recursive prefix system handles every reading and every open test. -/
open Set Filter Topology Function
noncomputable section
namespace IU234.Fusion
variable {w : Weights}

structure Stage (k : ℕ) where
  m : ℕ
  a : Tape → Tape
  prev : ℕ
  dep : ∀ x y, Ag k x y → a x = a y

theorem Stage.fin {k : ℕ} (s : Stage k) : (range s.a).Finite := by
  let pad (p : Fin k → Bool) : Tape := fun i => if h : i < k then p ⟨i,h⟩ else false
  refine (finite_range (s.a ∘ pad)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨fun i => x i, s.dep _ x fun i hi => dite_eq_left hi⟩

structure Step (u : ℕ → Reading w) (G U : Set Tape) {k : ℕ} (s : Stage k)
    (s' : Stage (k+1)) where
  t : Tape
  b : ℕ
  le : s.m ≤ b
  lt : b < s'.m
  inc : s.prev < s'.prev
  fit : Fit u G U k s.m s.a s'.prev b t
  pad : ∀ i, b ≤ i → w.w i ≤ eps k
  mass : w.w k ≤ ∑ i ∈ Finset.Ico b s'.m, w.w i ∧
      (∑ i ∈ Finset.Ico b s'.m, w.w i) ≤ w.w k + eps k
  rule : ∀ x i, s'.a x i = if i < s.m then s.a x i else if i < b then t i else x k

theorem advance (u : ℕ → Reading w) {G U : Set Tape} (hg : IsGδ G) (dg : Dense G)
    (ho : IsOpen U) (du : Dense U) (gc : Good u G) (k : ℕ) (s : Stage k) :
    ∃ s' : Stage (k+1), Nonempty (Step u G U s s') := by
  obtain ⟨L,N,t,inc,mn,hf⟩ := filler u G U hg dg ho du gc k s.m s.a s.fin s.prev
  obtain ⟨b,e,nb,be,pad,mass⟩ := crossing w k N
  let a (x : Tape) (i : ℕ) := if i < s.m then s.a x i else if i < b then t i else x k
  have dep (x y : Tape) (h : Ag (k+1) x y) : a x = a y := by
    funext i
    simp only [a, s.dep x y (fun j hj => h j (by omega)), h k (by omega)]
  have cut {z : Tape} (h : Ag b z t) : Ag N z t := fun i hi => h i (hi.trans_le nb)
  refine ⟨⟨e,a,L,dep⟩, ⟨⟨t,b,mn.trans nb,be,inc,?_,pad,mass,fun _ _ => rfl⟩⟩⟩
  exact ⟨fun z hz => hf.1 z (cut hz), fun z gz hz => hf.2.1 z gz (cut hz),
    fun z gz hz z' gz' hz' => hf.2.2 z gz (cut hz) z' gz' (cut hz')⟩

structure Chain (u : ℕ → Reading w) (G : Set Tape) (U : ℕ → Set Tape) where
  s : ∀ k, Stage k
  start : (s 0).m = 0
  step : ∀ k, Step u G (U k) (s k) (s (k+1))

theorem exists_chain (u : ℕ → Reading w) {G : Set Tape} {U : ℕ → Set Tape}
    (hg : IsGδ G) (dg : Dense G) (ho : ∀ k, IsOpen (U k)) (du : ∀ k, Dense (U k))
    (gc : Good u G) : Nonempty (Chain u G U) := by
  choose next ok using fun k => advance u hg dg (ho k) (du k) gc k
  let s : ∀ k, Stage k := Nat.rec ⟨0,fun _ => zero,0,fun _ _ _ => rfl⟩ next
  exact ⟨⟨s,rfl,fun k => Classical.choice (ok k (s k))⟩⟩

namespace Chain
variable {u : ℕ → Reading w} {G : Set Tape} {U : ℕ → Set Tape} (c : Chain u G U)
def m (k : ℕ) := (c.s k).m
def L (k : ℕ) := (c.s (k+1)).prev
def h (x : Tape) (i : ℕ) := (c.s (i+1)).a x i
def tail (k : ℕ) (x : Tape) := mix (c.m k) (c.step k).t (c.h x)

theorem grow : StrictMono c.m :=
  strictMono_nat_of_lt_succ fun k => (c.step k).le.trans_lt (c.step k).lt

theorem levels : StrictMono c.L :=
  strictMono_nat_of_lt_succ fun k => (c.step (k+1)).inc

private theorem stable (x : Tape) (i : ℕ) {k l : ℕ} (hi : i < c.m k) (kl : k ≤ l) :
    (c.s l).a x i = (c.s k).a x i := by
  induction l, kl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [(c.step l).rule, ite_eq_left (show i < (c.s l).m from hi.trans_le (c.grow.monotone hl))]
    exact ih

theorem prefix_eq (x : Tape) (k i : ℕ) (hi : i < c.m k) : c.h x i = (c.s k).a x i := by
  rcases le_total k (i+1) with p | p
  · exact c.stable x i hi p
  · exact (c.stable x i (lt_of_lt_of_le (Nat.lt_succ_self i) (c.grow.id_le _)) p).symm

theorem block (x : Tape) {k i : ℕ} (lo : c.m k ≤ i) (hi : i < c.m (k+1)) :
    c.h x i = if i < (c.step k).b then (c.step k).t i else x k := by
  rw [c.prefix_eq x _ _ hi, (c.step k).rule, ite_eq_right (show ¬ i < (c.s k).m from lo.not_gt)]

theorem cont : Continuous c.h := by
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x (i+1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with y hy
  exact congrFun ((c.s (i+1)).dep y x (PiNat.mem_cylinder_iff.mp hy)).symm i

theorem inj : Injective c.h := by
  intro x y eq
  funext k
  have e := congrFun eq (c.step k).b
  have lo : c.m k ≤ (c.step k).b := (c.step k).le
  have hi : (c.step k).b < c.m (k+1) := (c.step k).lt
  simpa only [c.block x lo hi, c.block y lo hi, ite_eq_right (lt_irrefl _)] using e

theorem red : ∀ x y, Ew w x y ↔ Ew w (c.h x) (c.h y) := by
  refine exact_encoding w c.h c.m (fun k => (c.step k).b) c.start
    (fun k => ⟨(c.step k).le,(c.step k).lt⟩) (fun k => (c.step k).mass) ?_
  intro k i lo hi x y
  rw [c.block x lo hi,c.block y lo hi]
  by_cases lt : i < (c.step k).b
  · simp [lt, lt.not_ge]
  · simp [lt,le_of_not_gt lt]

theorem fits (k : ℕ) (x : Tape) : Ag (c.step k).b (c.tail k x) (c.step k).t := by
  intro i hi
  unfold tail mix
  split
  · rfl
  · rename_i he
    rw [c.block x (le_of_not_gt he) (hi.trans (c.step k).lt),ite_eq_left hi]

theorem restore (k : ℕ) (x : Tape) : mix (c.m k) ((c.s k).a x) (c.tail k x) = c.h x := by
  funext i
  by_cases p : i < c.m k
  · exact (ite_eq_left p).trans (c.prefix_eq x k i p).symm
  · simp [mix,tail,p]

theorem inside (eq : G = ⋂ k, U k) (x : Tape) : c.h x ∈ G := by
  refine (Set.ext_iff.mp eq (c.h x)).mpr (mem_iInter.mpr ?_)
  intro k
  rw [← c.restore k x]
  exact (c.step k).fit.1 _ (c.fits k x) x

/-- Switching an earlier prefix leaves every later filler and data block untouched. -/
theorem switch (k : ℕ) (x y : Tape) :
    mix (c.m k) ((c.s k).a y) (c.tail k x) = c.h (mix k y x) := by
  funext i
  by_cases p : i < c.m k
  · rw [c.prefix_eq _ _ _ p,(c.s k).dep (mix k y x) y (fun j hj => ite_eq_left hj)]
    exact ite_eq_left p
  have later (l : ℕ) (kl : k ≤ l) : i < c.m l →
      (c.s l).a x i = (c.s l).a (mix k y x) i := by
    induction l, kl using Nat.le_induction with
    | base => exact fun hi => (p hi).elim
    | succ l kl ih =>
      intro _
      rw [(c.step l).rule, (c.step l).rule]
      split
      · exact ih (by assumption)
      · simp [mix,kl.not_gt]
  have ki := (c.grow.id_le k).trans (le_of_not_gt p)
  have e := later (i+1) (ki.trans (Nat.le_succ _)) ((Nat.lt_succ_self i).trans_le (c.grow.id_le _))
  simp only [mix,tail,ite_eq_right p]
  exact e

theorem live (eq : G = ⋂ k, U k) (k : ℕ) (x : Tape) : c.tail k x ∈ Tails (c.m k) (c.s k).a G := by
  intro y
  rw [c.switch]
  exact c.inside eq _


/-- First replace the past at step k, then replace the future at step k+1. -/
theorem truncate (eq : G = ⋂ k, U k) (r k : ℕ) (hr : r ≤ k) (n : ℕ)
    (lo : c.L k ≤ n) (hi : n < c.L (k+1)) (x : Tape) :
    (u r).d n (c.h x) (c.h (single k (x k))) ≤ eps k + eps (k+1) := by
  let y := mix k zero x
  let z := single k (x k)
  have first := (c.step k).fit.2.1 _ (c.live eq k x) (c.fits k x) x r hr n lo
  change (u r).d n (mix (c.m k) ((c.s k).a x) (c.tail k x))
    (mix (c.m k) ((c.s k).a zero) (c.tail k x)) ≤ eps k at first
  rw [c.restore, c.switch] at first
  have agree : Ag (k+1) y z := by
    intro i hi'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with lt | rfl
    · simp [y,z,mix,zero,single,lt,lt.ne]
    · simp [y,z,mix,single]
  have second := (c.step (k+1)).fit.2.2 _ (c.live eq _ y) (c.fits _ y)
    _ (c.live eq _ z) (c.fits _ z) y r (Nat.le_succ_of_le hr) n hi
  change (u r).d n (mix (c.m (k+1)) ((c.s (k+1)).a y) (c.tail (k+1) y))
    (mix (c.m (k+1)) ((c.s (k+1)).a y) (c.tail (k+1) z)) ≤ eps (k+1) at second
  rw [c.restore, (c.s (k+1)).dep y z agree, c.restore] at second
  exact (dist_triangle _ ((u r).read (c.h y) n) _).trans (add_le_add first second)

end Chain
end IU234.Fusion

namespace IU234
open InvariantsUniversality.ThirdPower

def Copy (E : Tape → Tape → Prop) (C : Set Tape) (h : Tape → Tape) : Prop :=
  Continuous h ∧ Injective h ∧ Red E E h ∧ ∀ x, h x ∈ C

theorem fuse_dense {w : Weights} (u : ℕ → Reading w) {G : Set Tape}
    (hg : IsGδ G) (dg : Dense G) (gc : Good u G) :
    ∃ h, Copy (Ew w) G h ∧ ∀ r x y, Tendsto (fun n => (u r).d n (h x) (h y)) atTop (𝓝 0) := by
  obtain ⟨U,ho,eq⟩ := hg.eq_iInter_nat
  have du (k : ℕ) : Dense (U k) := dg.mono (eq.subset.trans (iInter_subset _ k))
  obtain ⟨c⟩ := Fusion.exists_chain u hg dg ho du gc
  exact ⟨c.h, ⟨c.cont,c.inj,c.red,c.inside eq⟩,
    fun r => obstruction (u r) c.h c.L c.levels c.red r (c.truncate eq r)⟩

end IU234
