import IU11121Model
/-! Internal bounds on both measured-creature orders. A transitive
ground set contains the arities and every natural. Thirteen iterations
of Power Set suffice to hold every condition. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

def StandardApp (V : ZFCModel.{0}) : Prop :=
  ∀ f x, (¬ ∃! y, V.atPair f x y) → V.app f x = V.empty

theorem normalized {W : ZFCModel.{0}} {R : Forcing.Order W.toSets}
    (A : Presentation R) {G : Set W.obj} (h : Forcing.Generic R G) :
    StandardApp (extension A h) := by
  intro f x no
  change ¬ ∃! y, edge h f x y at no
  change app A h f x = check A h W.empty
  unfold app
  rw [dite_eq_right_of_eq_false (eq_false no)]

def tower (V : ZFCModel.{0}) (H : V.obj) : Nat → V.obj
  | 0 => H
  | n+1 => V.power (tower V H n)

variable {H N Φ p : V.obj} {n m : Nat}

theorem tower_mono (tr : V.isTrans H) (le : n ≤ m) : V.sub (tower V H n) (tower V H m) := by
  have step (i : Nat) : V.sub (tower V H i) (tower V H (i+1)) := by
    induction i with
    | zero => exact fun x h => (V.laws.power_spec _ _).mpr (tr _ h)
    | succ i ih =>
      intro x hx
      exact (V.laws.power_spec _ _).mpr fun z hz => ih z ((V.laws.power_spec _ _).mp hx z hz)
  intro x hx
  induction le with
  | refl => exact hx
  | step h ih => exact step _ _ ih

theorem paired {a b : V.obj} (ha : V.mem a (tower V H n)) (hb : V.mem b (tower V H n)) :
    V.mem (V.ordered a b) (tower V H (n+2)) := by
  apply (V.laws.power_spec _ _).mpr
  intro u hu
  apply (V.laws.power_spec _ _).mpr
  intro z hz
  rcases (V.laws.pair_spec _ _ _).mp hu with rfl|rfl
  · exact ((Forcing.singleton_iff V.laws _ _).mp hz).symm ▸ ha
  rcases (V.laws.pair_spec _ _ _).mp hz with rfl|rfl
  · exact ha
  · exact hb

theorem map_level {f s r : V.obj} (hf : V.Map f s r) (hs : V.sub s (tower V H n))
    (hr : ∀ i, V.mem i s → V.mem (V.app f i) (tower V H n)) :
    V.mem f (tower V H (n+3)) := by
  apply (V.laws.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := hf.1 _ hz
  exact paired (V := V) (hs i hi) (hr i hi)

theorem condition_bound (std : StandardApp V) (d : Kind)
    (tr : V.isTrans H) (ho : V.mem V.omega H) (hn : V.mem N H)
    (hp : InternalTree.Condition V.toSets d Φ N p) : V.mem p (tower V H 13) := by
  have nt := tr _ ho
  have ot : V.sub V.two H := fun t ht => nt t
    (V.omega_ord.1 _ (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)) _ ht)
  have ari (i) : V.sub (arity V.toSets d N i) H := by
    cases d with
    | random => exact fun z hz => nt z (V.omega_ord.1 _
        (V.laws.infinity.1.2 _ V.laws.infinity.1.1) _ hz)
    | star =>
      change V.sub (V.app N i) H
      by_cases t : ∃! y, V.atPair N i y
      · obtain ⟨y,hy,u⟩ := t
        rw [V.laws.application _ _ _ hy u]
        have e := tr _ (tr _ hn _ hy) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
        exact tr _ (tr _ e _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
      · rw [std _ _ t]
        exact fun z h => (V.laws.empty_spec z h).elim
  have word (i w) (hw : V.Map w (arity V.toSets d N i) V.two) : V.mem w (tower V H 3) :=
    map_level (V := V) (n := 0) hw (ari i) (fun z hz => ot _ (hw.2 z hz).1)
  obtain ⟨T,r,⟨⟨B,pB⟩,_,cells⟩,_,_⟩ := hp
  have data (s) (hs : V.mem s T) :
      V.mem s (tower V H 10) ∧ V.mem (V.app p s) (tower V H 10) := by
    obtain ⟨_,_,k,l,g,P,cell,⟨ko,⟨Y,sy⟩,sn⟩,⟨lo,_,⟨u,um,gu⟩,_,allowed,_⟩,_⟩ := cells s hs
    have kg : V.sub k H := fun z hz => nt _ (V.omega_ord.1 _ ko _ hz)
    have sl : V.mem s (tower V H 6) := map_level (V := V) (n := 3) sy
      (fun i hi => tower_mono (V := V) (n := 0) tr (by decide : 0 ≤ 3) _ (kg _ hi))
      (fun i hi => word i _ (sn i hi))
    have gl : V.mem g (tower V H 3) := map_level (V := V) (n := 0) gu
      (fun z hz => ari k _ (um _ hz)) (fun z hz => ot _ (gu.2 _ hz).1)
    have pl : V.mem P (tower V H 4) := (V.laws.power_spec _ _).mpr
      (fun w hw => word k w (allowed w hw).1)
    have gp := paired (V := V) (tower_mono (V := V) tr (by decide : 3 ≤ 4) _ gl) pl
    have lp := paired (V := V) (tower_mono (V := V) tr (by decide : 0 ≤ 6) _ (nt l lo)) gp
    refine ⟨tower_mono (V := V) tr (by decide : 6 ≤ 10) _ sl,?_⟩
    unfold Cell at cell
    rw [cell]
    exact paired (V := V) (tower_mono (V := V) tr (by decide : 0 ≤ 8) _ (nt k ko)) lp
  exact map_level (V := V) (n := 10) pB (fun s h => (data s h).1) (fun s h => (data s h).2)

end IU11121.Extension
