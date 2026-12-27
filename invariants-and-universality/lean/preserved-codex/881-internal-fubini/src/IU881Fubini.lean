import IU881PieceBound
/-! Full conull Fubini for internal events in the literal Fair
presentation, in both orders. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

variable {p : Real M → Real M → Prop}

theorem first_full {q : Real M → Prop} (h : Fair M q) :
    joint (fun x _ => q x) :=
  (select_fair (ev_in M) (fun _ _ e => ev_inj e) q).mpr h

theorem every_to_joint (ad : AD M) (d : binaryD p) (h : ∀ x, Fair M (p x)) : joint p := by
  obtain ⟨G,t,g⟩ := selector_pieces ad d h
  let q := fun i : N M => fun z : Real M =>
    IU821FO.Env M G i (frontTape z) ∨ p (frontTape z) (backTape z)
  have v : dataD q := by
    intro Γ A i z u e
    have f := selectV (ev_in M) e
    exact (IU821FO.envD G u f).or (d f (selectV (odd_in M) e))
  have a (i) : Fair M (q i) := by
    obtain ⟨C,c⟩ := t i
    exact one_piece d c
  apply ((fair_all ad v a).inter (first_full g)).mono
  intro z e
  apply Classical.byContradiction; intro no
  exact e.2 (fun i => (e.1 i).resolve_right no)

theorem conditionalD (d : binaryD p) (a : RV A r) :
    D A fun t => Fair M (p (r t)) := by
  apply fairD
  intro Δ B l y e v
  exact d (show RV B (fun b => r (l b)) from a.v.pull e) v

theorem fubini (ad : AD M) (d : binaryD p) :
    joint p ↔ Fair M (fun x => Fair M (p x)) := by
  refine ⟨sections ad d,fun h => ?_⟩
  let q := fun x y => Fair M (p x) → p x y
  have dq : binaryD q := fun a b => (conditionalD d a).imp (d a b)
  have a (x) : Fair M (q x) := by
    by_cases u : Fair M (p x)
    · exact u.mono (fun _ e _ => e)
    · exact (fair_true M).mono (fun _ _ e => (u e).elim)
  exact ((every_to_joint ad dq a).inter (first_full h)).mono (fun _ e => e.1 e.2)

theorem interchange (ad : AD M) (d : binaryD p) :
    (Fair M fun x => Fair M (p x)) ↔ (Fair M fun y => Fair M fun x => p x y) :=
  (fubini ad d).symm.trans ((swap_joint p).trans (fubini ad (fun y x => d x y)))

theorem coded_interchange (ad : AD M) (B : M.obj) :
    (Fair M fun x => Fair M fun y => M.mem (M.ordered x.v y.v) B) ↔
    (Fair M fun y => Fair M fun x => M.mem (M.ordered x.v y.v) B) :=
  interchange ad (fun x y => (x.v.ord y.v).mem (V.const B))

theorem no_bad_sections (ad : AD M) : ¬ BadSections M := by
  rintro ⟨B,_,u,v⟩
  obtain ⟨y,t⟩ := realize ((coded_interchange ad B).mp ((fair_true M).mono fun x _ => u x))
  exact v y t

theorem freeze_exact (ad : AD M) (ha : lists M I a) (hn : M.mem n.v I)
    (H : M.obj) {q : M.obj → M.obj → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj},
      V A x → V A y → D A (fun z => q (x z) (y z))) :
    (Fair M fun z => q (read M (vector M I a z) n.v) (value M I a H z)) ↔
    (Fair M fun x => Fair M fun y => q (entry M a n.v y) (rowOutput I a H n x y)) :=
  (joint_row_law ha hn H q).symm.trans (fubini ad (fun u v =>
    d (V.degree (joinV (RV.const _) v)) (rowOutputV I a H n u v)))

theorem vertical_rigidity_conflict (ad : AD M) (h : ¬ rigidity M I a) :
    BadSlice M :=
  (rigidity_failure ad h).resolve_left (no_bad_sections ad)

theorem two_tests (M : Model.{u}) (bad : ¬ Printed M) :
    AD M ∧ (lostRow M ∨ fixedProgram M) := by
  obtain ⟨ad,_,h⟩ := remaining_tests M bad
  refine ⟨ad,?_⟩
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr (constant_program ad h)
  · exact .inr (common_program ad h)
  · exact (no_bad_sections ad h).elim

end IU881.Freeze
