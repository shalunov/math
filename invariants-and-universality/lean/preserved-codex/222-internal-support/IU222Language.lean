import IU222Cost
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {f g b a i h : Γ → M.obj}

theorem shift {R : Γ × M.obj → Prop} (d : D A.up R) :
    D A.up.up (fun t => R (t.1.1,t.2)) := by
  apply D.pull (B:=A.up.up) (r:=fun t => (t.1.1,t.2)) d
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩

theorem d_rows (u : V A i) (v : V A f) :
    D A (fun t => Rows M (i t) (f t)) := by unfold Rows ArrayOf row; fu

theorem d_draw (u : V A i) (v : V A a) (w : V A f) :
    V A (fun t => draw M (i t) (a t) (f t)) := by
  apply V.pick (r:=fun t => ArrayOf M (i t) (fun j => degree (X M (a t) (f t) j))) (V.const _)
  unfold ArrayOf X row; fu

theorem d_restrict (u : V A i) (w : V A f) :
    V A (fun t => restrict M (i t) (f t)) := by
  apply V.pick (r:=fun t => ArrayOf M (i t) (fun j => (row M (f t) j).v)) (V.const _)
  unfold ArrayOf row; fu

theorem d_splice (u : V A i) (v : V A a) (w : V A f) (q : V A g) :
    V A (fun t => splice M (i t) (a t) (f t) (g t)) := by
  apply V.pick (r:=fun t => ArrayOf M (i t)
    (fun j => (row M (if M.mem j (a t) then f t else g t) j).v)) (V.const _)
  unfold ArrayOf row; fu

theorem d_redraw (u : V A i) (v : V A a) (w : V A f) (q : V A g) :
    V A (fun t => redraw M (i t) (a t) (f t) (view M (g t))) := by
  apply V.pick (r:=fun t => ArrayOf M (i t)
    (fun j => (view M (if j=f t then (view M (g t)).v else read M (a t) j)).v)) (V.const _)
  unfold ArrayOf; fu

theorem d_finite (u : V A i) : D A (fun t => FiniteIn M (i t)) := by unfold FiniteIn; fo

theorem d_degrees (u : V A i) : D A (fun t => DegreeSet M (i t)) := by unfold DegreeSet; fu

theorem d_countable (u : V A i) : D A (fun t => CountableIn M (i t)) := by unfold CountableIn; fo

theorem d_bit {x : Γ → Real M} {j : Γ → N M} (a : RV A x) (c : Num A j) :
    Num A (fun t => bit (x t) (j t)) := a.bit.call c

theorem d_budget {j : Γ → N M} (u : V A i) (v : V A a) (w : V A f) (q : Num A j) :
    D A (fun t => Budget M (i t) (a t) (f t) (j t)) := by unfold Budget; fu

theorem d_sites {j n : Γ → N M} (u : V A i) (v : V A a) (w : V A f)
    (q : Num A j) (p : Num A n) :
    D A (fun t => Sites M (i t) (a t) (f t) (j t) (n t)) := by unfold Sites; fu

theorem d_hit {j n : Γ → N M} (u : V A i) (v : V A a) (w : V A f) (l : V A g)
    (q : Num A j) (p : Num A n) :
    D A (fun t => Hit M (i t) (a t) (f t) (g t) (j t) (n t)) := by
  unfold Hit row
  repeat' first | with_reducible apply d_bit | fu1

theorem d_null {R : Γ → M.obj → Prop} (u : V A i)
    (d : D A.up (fun t => R t.1 t.2)) : D A (fun t => Null M (i t) (R t)) := by
  have e := shift (shift (shift (shift (shift (shift (shift d))))))
  unfold Null Cover
  repeat' first | with_reducible apply d_sites | with_reducible apply d_hit |
    with_reducible apply d_budget | with_reducible apply d_rows | fu1
  exact e

theorem d_typical {R : Γ → M.obj → Prop} (u : V A i)
    (d : D A.up (fun t => R t.1 t.2)) : D A (fun t => Typical M (i t) (R t)) :=
  d_null (R:=fun t r => ¬ R t r) u d.neg

syntax "fc1" : tactic
macro_rules
 | `(tactic| fc1) => `(tactic| first
   | with_reducible apply d_rows | with_reducible apply d_draw
   | with_reducible apply d_restrict | with_reducible apply d_splice
   | with_reducible apply d_redraw | with_reducible apply d_degrees
   | with_reducible apply d_finite | with_reducible apply d_countable
   | with_reducible apply d_bit | with_reducible apply d_typical
   | with_reducible apply d_null | fu1)
macro "fc" : tactic => `(tactic| repeat' fc1)

def UniverseRows (M : Model.{u}) (I : M.obj) :=
  M.power (M.power (M.power (M.sUnion (M.pair I (M.power M.omega)))))

theorem rows_bound {I r : M.obj} (hr : Rows M I r) :
    M.mem r (UniverseRows M I) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨j,hj,rfl⟩ := (hr _).mp hz
  let B := M.sUnion (M.pair I (M.power M.omega))
  have hj' : M.mem j B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hj⟩
  have hv : M.mem (row M r j).v B := (M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.power_spec _ _).mpr (row M r j).sub⟩
  apply (M.power_spec _ _).mpr
  intro y hy
  apply (M.power_spec _ _).mpr
  intro a ha
  rcases (M.pair_spec _ _ _).mp hy with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp ha with rfl|rfl <;> exact hj'
  · rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
    · exact hj'
    · exact hv

theorem event_set (I : M.obj) {E : M.obj → Prop} (d : D (base M) E) :
    ∃ B, ∀ r, M.mem r B ↔ Rows M I r ∧ E r := by
  obtain ⟨B,h⟩ := sep (UniverseRows M I) ((d_rows (V.const I) (V.root M)).and d)
  exact ⟨B,fun r => (h r).trans ⟨And.right,fun e => ⟨rows_bound e.1,e⟩⟩⟩

theorem fair_formula (M : Model.{u}) (I : M.obj) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ E,
      φ.holds M.mem (push E s) ↔ Null M I (fun r => M.mem r E) :=
  D.formula (r:=fun E => Null M I (fun r => M.mem r E)) (by fc)
end IU222FO
