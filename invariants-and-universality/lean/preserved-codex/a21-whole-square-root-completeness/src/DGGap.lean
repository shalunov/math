import DGProfiles

/-! An earliest differing inherited digit cannot collide in any matched
cell pair with the same oriented Feldman rank. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable {t : ℕ}

def firstGap (j k : B.Out) (i : B.Ix) :=
  i.val < B.F.r ∧ j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide) ∧
    ∀ u : Fin (B.F.u+1), u.val < i.val → j u = k u

theorem inherited_gap (h : t ≤ B.F.r) (j k : B.Out)
    (hne : trim ((h.trans (Nat.le_succ _)).trans B.F.grid.wide) j ≠
      trim ((h.trans (Nat.le_succ _)).trans B.F.grid.wide) k) :
    ∃ i : B.Ix, i.val < t ∧ firstGap B j k i := by
  classical
  let hw := (h.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
  have ex : ∃ i : Fin t, j (i.castLE hw) ≠ k (i.castLE hw) :=
    Function.ne_iff.mp hne
  let u := Finset.univ.filter (fun i : Fin t => j (i.castLE hw) ≠ k (i.castLE hw))
  have hu : u.Nonempty := by
    obtain ⟨i,hi⟩ := ex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let d := u.min' hu
  refine ⟨d.castLE (h.trans (Nat.le_succ _)),d.isLt,d.isLt.trans_le h,
    (Finset.mem_filter.mp (u.min'_mem hu)).2,?_⟩
  intro i hi
  by_contra ne
  let x : Fin t := ⟨i.val,hi.trans d.isLt⟩
  have hx : x ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
  exact (not_lt_of_ge (u.min'_le x hx)) hi

theorem gap_mode (j k : B.Out) (i : B.Ix) (h : firstGap B j k i) (b : Bool) :
    useChart T B b j (i.castLE B.F.grid.wide) ≠ useChart T B b k (i.castLE B.F.grid.wide) := by
  have hi := h.1
  let ht := (show i.val+1 ≤ B.F.r from hi).trans (Nat.le_succ B.F.r)
  let hw := ht.trans B.F.grid.wide
  have hk := Nat.le_of_lt hi
  have eq : trim ((hk.trans (Nat.le_succ _)).trans B.F.grid.wide) j =
      trim ((hk.trans (Nat.le_succ _)).trans B.F.grid.wide) k :=
    funext fun z => h.2.2 _ z.isLt
  have he := congrArg (atMode T b n i.val) eq
  rw [← use_prefix T B hk,← use_prefix T B hk] at he
  intro bad
  have hf : trim hw (useChart T B b j) = trim hw (useChart T B b k) := by
    funext d
    by_cases hd : d.val < i.val
    · exact congrFun he ⟨d.val,hd⟩
    · have hv : d = Fin.last i.val := Fin.ext (by rw [Fin.val_last]; omega)
      subst d
      exact bad
  have hg := use_prefix T B (show i.val+1 ≤ B.F.r from hi) b
  have hh := (atMode T b n (i.val+1)).injective
    ((hg j).symm.trans (hf.trans (hg k)))
  exact h.2.1 (congrFun hh (Fin.last i.val))

def localRow (j : B.Out) (c : B.Cell) := useChart T B (switch B c) j

theorem disjoint (j k : B.Out) (i : B.Ix) (h : firstGap B j k i) (c d : B.Cell) (x y : B.Time)
    (he : B.F.oldCode (B.atom (localRow T B j c) c x) i =
      B.F.oldCode (B.atom (localRow T B k d) d y) i) :
    B.idAt (localRow T B j c) c i ≠ B.idAt (localRow T B k d) d i := by
  intro hh
  have hp := congrArg (switch B) (B.id_fields hh).2.2
  rw [switch_toggle,switch_toggle] at hp
  apply B.rank_ne _ _ _ _ _ _ _ _ he hh
  rw [B.selected_inherited _ _ _ h.1,B.selected_inherited _ _ _ h.1,localRow,localRow,hp]
  exact gap_mode T B j k i h _

end ToralAbC.Nested.DualGauge
