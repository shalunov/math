import CrossNames
/-! The nominal countable Skolem hull gives an actual elementary domain.
The inclusion into its source need not be transitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open IU11121

noncomputable abbrev hull (V : ZFCModel.{0}) : ZFCModel.{0} :=
  ⟨Hull.small V.toSets,Hull.laws V.toSets V.laws⟩

theorem small_hull (V : ZFCModel.{0}) : Countable (hull V).obj :=
  Set.countable_range (fun c => Hull.run V.toSets c 0)

structure Elementary (M V : ZFCModel.{0}) where
  j : M.obj → V.obj
  inj : Function.Injective j
  elementary : ∀ (p : Formula) s, p.holds M.mem s ↔ p.holds V.mem (j ∘ s)
  mem : ∀ x y, V.mem (j x) (j y) ↔ M.mem x y
  zero : j M.empty = V.empty
  succ : ∀ n, j (M.succ n) = V.succ (j n)
  omega : j M.omega = V.omega
  apply_eq : ∀ f x, j (M.app f x) = V.app (j f) (j x)
  onto : ∀ f x y, M.Onto f x y → V.Onto (j f) (j x) (j y)
  ord : ∀ x, M.Ordinal x ↔ V.Ordinal (j x)

noncomputable def hullMap (V : ZFCModel.{0}) : Elementary (hull V) V where
  j := fun x => x.val
  inj := fun _ _ h => Subtype.ext h
  elementary := Hull.holds V.toSets
  mem := fun _ _ => Iff.rfl
  zero := rfl
  succ := fun _ => rfl
  omega := rfl
  apply_eq := fun _ _ => rfl
  onto := fun _ _ _ => (Hull.onto _ _ _ _).mp
  ord := Hull.ord _

namespace Elementary
variable (e : Elementary M V) (w : WellFounded V.mem)

theorem founded (e : Elementary M V) (w : WellFounded V.mem) : WellFounded M.mem :=
  (InvImage.wf e.j w).mono (fun _ _ h => (e.mem _ _).mpr h)

include w in
theorem naturals (x : V.obj) (h : V.mem x V.omega) :
    ∃ n, M.mem n M.omega ∧ e.j n = x := by
  induction x using w.induction with
  | _ x ih =>
    rcases V.pred _ h with hx | ⟨y,hy,rfl⟩
    · exact ⟨_,M.laws.infinity.1.1,e.zero.trans hx.symm⟩
    obtain ⟨n,hn,t⟩ := ih y ((V.mem_succ _ _).mpr (.inr rfl)) hy
    exact ⟨_,M.laws.infinity.1.2 _ hn,(e.succ n).trans (congrArg _ t)⟩

include w in
theorem full {a : M.obj} (ha : Count M a) (t : V.obj) (ht : V.mem t (e.j a)) :
    ∃ x, M.mem x a ∧ e.j x = t := by
  have ne : ∃ x, M.mem x a := by
    by_contra hn
    have z : a = M.empty := M.laws.ext _ _ (fun x =>
      ⟨fun h => (hn ⟨x,h⟩).elim,fun h => (M.laws.empty_spec _ h).elim⟩)
    rw [z,e.zero] at ht
    exact V.laws.empty_spec _ ht
  obtain ⟨f,m,o⟩ := onto_of_small ha ne
  obtain ⟨i,hi,k⟩ := e.onto _ _ _ o _ ht
  rw [e.omega] at hi
  obtain ⟨n,hn,rfl⟩ := e.naturals w i hi
  exact ⟨_,(m.2 _ hn).1,(e.apply_eq _ _).trans k⟩

theorem candidate (w : WellFounded V.mem) :
    let W := (hullMap V).founded w
    Countable (hull V).obj ∧ Function.Injective (collapse W) ∧
    (∀ x ∈ ZFSet.range (collapse W), ∀ y ∈ x, y ∈ ZFSet.range (collapse W)) ∧
    ∀ (p : Formula) s, p.holds (hull V).mem s ↔ p.holds V.mem ((hullMap V).j ∘ s) :=
  ⟨small_hull V,faithful _,transitive_range _,(hullMap V).elementary⟩

end Elementary

end IU13B2.Dyadic.Cross
