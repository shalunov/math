import CrossInduced
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

/-- A set-sized transitive copy in V. The identification is exact on all members,
and is not an arbitrary correspondence to an external well-founded universe. -/
structure Copy (M V : ZFCModel.{0}) (U : V.obj) where
  small : Count V U
  transitive : V.isTrans U
  j : M.obj → V.obj
  inj : Function.Injective j
  range_eq : ∀ z, V.mem z U ↔ ∃ x, j x = z
  relation : ∀ x y, V.mem (j x) (j y) ↔ M.mem x y

noncomputable def numeral (V : ZFCModel.{0}) : ℕ → V.obj
  | 0 => V.empty
  | i+1 => V.succ (numeral V i)

theorem standard (w : WellFounded V.mem) (z : V.obj) (hz : V.mem z V.omega) :
    ∃ n, numeral V n = z := by
  induction z using w.induction with
  | _ z ih =>
    rcases V.pred _ hz with h|⟨x,h,rfl⟩
    · exact ⟨0,h.symm⟩
    obtain ⟨n,rfl⟩ := ih _ ((V.mem_succ _ _).mpr (.inr rfl)) h
    exact ⟨n+1,rfl⟩

namespace Copy
variable {U : V.obj} (c : Copy M V U)

def inclusion : Inclusion M V where
  j := c.j
  inj := fun _ _ h => c.inj h
  members := by
    intro x z
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := (c.range_eq _).mp (c.transitive _
        ((c.range_eq _).mpr ⟨x,rfl⟩) _ hz)
      exact ⟨y,(c.relation _ _).mp hz,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (c.relation _ _).mpr hy

include c in
theorem founded (w : WellFounded V.mem) : WellFounded M.mem :=
  (InvImage.wf c.j w).mono (fun _ _ h => (c.relation _ _).mpr h)

theorem enumerated (w : WellFounded V.mem) :
    ∃ b, V.Map b V.omega U ∧ V.Onto b V.omega U ∧
      ∀ x, ∃ n, V.app b (numeral V n) = c.j x := by
  obtain ⟨b,m,o⟩ := onto_of_small c.small ⟨_,(c.range_eq _).mpr ⟨M.empty,rfl⟩⟩
  refine ⟨b,m,o,?_⟩
  intro x
  obtain ⟨i,hi,t⟩ := o _ ((c.range_eq _).mpr ⟨x,rfl⟩)
  obtain ⟨n,rfl⟩ := standard w _ hi
  exact ⟨n,t⟩

include c in
theorem countable (w : WellFounded V.mem) : Countable M.obj := by
  obtain ⟨b,_,_,o⟩ := c.enumerated w
  choose f hf using o
  have inj : Function.Injective f := fun x y h => c.inj
    ((hf x).symm.trans ((congrArg (fun n => V.app b (numeral V n)) h).trans (hf y)))
  exact inj.countable

theorem actual (w : WellFounded V.mem) :
    collapse w U = ZFSet.range (collapse (c.founded w)) := by
  apply ZFSet.ext
  intro z
  rw [members,ZFSet.mem_range]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := (c.range_eq _).mp ht
    exact ⟨_,(collapse_inclusion _ _ c.inclusion x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(c.range_eq _).mpr ⟨x,rfl⟩,collapse_inclusion _ _ c.inclusion x⟩
end Copy

end IU13B2.Dyadic.Cross
