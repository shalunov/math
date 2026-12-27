import IU8101ThinSections

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

theorem Small.congr (e : ∀ x, M.mem x B.Y → (P x ↔ Q x)) : B.Small P ↔ B.Small Q :=
  ⟨fun t => t.mono (fun x hx => (e x hx).mpr),fun t => t.mono (fun x hx => (e x hx).mp)⟩

def Positive (B : ProductSpace M) (I J U x : M.obj) :=
  ¬ (B.block J).Small (B.Sec I U x)

theorem positiveD (B : ProductSpace M) (I J : M.obj) {U x : Γ → M.obj}
    (v : V A U) (u : V A x) : D A (fun z => B.Positive I J (U z) (x z)) :=
  ((B.block J).smallD (P:=fun z => B.Sec I (U z) (x z))
    (B.secD I v.up.up u.up.up (V.last _))).neg

namespace Divides
variable (s : B.Divides I J)
include s
theorem ku_bp (ad : AD M) (d : Definable (M:=M) P) (t : B.BP P) :
    B.Small P ↔ (B.block I).Small
      (fun x => ¬ (B.block J).Small (fun y => P (B.merge I x y))) := by
  refine ⟨s.small_sections ad,fun w => ?_⟩
  apply byContradiction
  intro h
  obtain ⟨k,l⟩ := (t.positive s.valid ad d).mp h
  obtain ⟨a,b,_,_,v⟩ := s.rectangle (s.valid.ball_open k) (s.valid.point k) (s.valid.basic k)
  have u := s.small_sections ad (P:=fun z => B.Ball k z ∧ ¬ P z) l
  apply s.first.baire a
  apply (w.union u).mono
  intro x hx r
  by_cases e : (B.block J).Small (fun y => P (B.merge I x y))
  · right
    intro f
    apply s.second.baire b
    apply (e.union f).mono
    intro y hy j
    by_cases m : P (B.merge I x y)
    · exact .inl m
    exact .inr ⟨v x y hx hy r j,m⟩
  exact .inl e

theorem positive_test (ad : AD M) (h : B.chart.Borel (B.chart.test U)) :
    Test (B.block I).chart (B.Positive I J U) := by
  have t := s.classify ad h
  have l : Test (B.block I).chart (fun x => ∃ b, B.Mark I J U b x) :=
    test_ex (fun n v => B.markD I J (V.const U) n v) t.test
  apply l.on_chart (B.positiveD _ _ (V.const _) (V.root M))
  intro x
  exact ((t.1 x.val x.property).positive s.second ad
    (fun v => B.secD I (V.const U) (V.const _) v)).symm

theorem mark_table (ad : AD M) (h : B.chart.Borel (B.chart.test U)) :
    ∃ G, On M M.omega G ∧ ∀ b : N M,
      M.sub (read M G b.v) (B.block I).Y ∧
      (B.block I).chart.Borel ((B.block I).chart.test (read M G b.v)) ∧
      ∀ x, M.mem x (B.block I).Y → (M.mem x (read M G b.v) ↔ B.Mark I J U b x) := by
  let C := (B.block I).chart
  let F := fun z => cut C (B.Mark I J U (asN M z))
  have w : V (base M) F := cutV C (T:=fun z => B.Mark I J U (asN M z))
    (B.markD I J (V.const U) (Num.norm (V.root M)).up.up (V.last _))
  obtain ⟨g,e⟩ := tab_spec M.omega w
  refine ⟨_,g,fun b => ?_⟩
  rw [e _ b.ok]
  unfold F
  rw [asN_v]
  have v := (s.classify ad h).test b
  exact ⟨cut_sub _ v.1,fun S σ => ⟨_,v.2 S σ,fun _ => Iff.rfl⟩,fun x hx => cut_iff C v.1 ⟨x,hx⟩⟩

/-- The actual internal Borel event of nonmeager sections. Both
directions use the same split of the same presented product. -/
theorem kuratowski_ulam (ad : AD M) (h : B.chart.Borel (B.chart.test U)) :
    ∃ W, M.sub W (B.block I).Y ∧ (B.block I).chart.Borel ((B.block I).chart.test W) ∧
      (∀ x, M.mem x (B.block I).Y → (M.mem x W ↔
        ¬ (B.block J).Small (fun y => M.mem (B.merge I x y) U))) ∧
      (¬ B.Small (fun z => M.mem z U) ↔ ¬ (B.block I).Small (fun x => M.mem x W)) := by
  let C := (B.block I).chart
  let W := cut C (B.Positive I J U)
  have v := s.positive_test ad h
  have e (x) (hx : M.mem x (B.block I).Y) : M.mem x W ↔ B.Positive I J U x :=
    cut_iff C v.1 ⟨x,hx⟩
  refine ⟨W,cut_sub _ v.1,fun S σ => ⟨_,v.2 S σ,fun _ => Iff.rfl⟩,e,?_⟩
  exact not_congr ((s.ku_bp ad (fun v => v.mem (V.const _)) (borel_bp s.valid ad h)).trans
    (Small.congr (fun x hx => (e x hx).symm)))

end Divides
end ProductSpace
end IU8101.FO
