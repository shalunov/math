import IU8101SectionTests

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

namespace Divides
variable (s : B.Divides I J)
include s

theorem classify_open (ad : AD M) (o : B.Open (fun x => M.mem x U)) : B.Classified I J U := by
  refine ⟨fun _ hx => (s.section_open o hx).bp s.second,fun b => ?_⟩
  let T := fun a x => ∃ y, M.mem y (B.block J).Y ∧ (B.block J).Ball a y ∧ B.Sec I U x y
  have t : IU8111DC.FamilyD T := by
    intro Δ W j x n v
    unfold T
    apply D.ex
    exact ((V.last _).mem (V.const _)).and
      (((B.block J).ballD n.up (V.last _)).and (B.secD _ (V.const _) v.up (V.last _)))
  have g : Test (B.block I).chart (fun x => ∀ a, (B.block J).Ref a b → T a x) :=
    test_all (fun n v => ((B.block J).refD n (Num.const _)).imp (t n v))
      (fun a => (test_const _ _).imp ((s.project_open o a).test (t (Num.const _) (V.root M))))
  apply Test.borel (P:=B.Mark I J U b)
  apply g.on_chart (B.markD _ _ (V.const _) (Num.const _) (V.root M))
  intro x
  exact ((s.section_open o x.property).local_iff s.second ad
    (fun v => B.secD I (V.const _) (V.const _) v)).symm

theorem classify_eq (t : B.Classified I J U)
    (e : ∀ z, M.mem z B.Y → (M.mem z H ↔ M.mem z U)) : B.Classified I J H := by
  refine ⟨fun x hx => (t.1 x hx).congr (fun y hy => (e _ (s.pair hx hy)).symm),fun b => ?_⟩
  apply Test.borel (P:=B.Mark I J H b)
  apply (t.test b).on_chart (B.markD _ _ (V.const _) (Num.const _) (V.root M))
  intro x
  exact Local.congr (fun y hy => (e _ (s.pair x.property hy)).symm)

theorem classify_neg (ad : AD M) (t : B.Classified I J U)
    (e : ∀ z, M.mem z B.Y → (M.mem z H ↔ ¬ M.mem z U)) : B.Classified I J H := by
  refine ⟨fun x hx => (t.1 x hx).neg.congr (fun y hy => (e _ (s.pair hx hy)).symm),fun b => ?_⟩
  have l : Test (B.block I).chart (fun x => ∃ a, (B.block J).Ref a b ∧ B.Mark I J U a x) :=
    test_ex (fun n v => ((B.block J).refD n (Num.const _)).and (B.markD _ _ (V.const _) n v))
      (fun a => (test_const _ _).and (t.test a))
  apply Test.borel (P:=B.Mark I J H b)
  apply l.neg.on_chart (B.markD _ _ (V.const _) (Num.const _) (V.root M))
  intro x
  exact ((t.1 _ x.property).negative s.second ad
    (fun v => B.secD _ (V.const _) (V.const _) v)).symm.trans
    (Local.congr (fun y hy => (e _ (s.pair x.property hy)).symm))

theorem classify_inter (t : B.Classified I J U) (v : B.Classified I J H)
    (e : ∀ z, M.mem z B.Y → (M.mem z K ↔ M.mem z U ∧ M.mem z H)) :
    B.Classified I J K := by
  refine ⟨fun x hx => ((t.1 x hx).inter (v.1 x hx)).congr
    (fun y hy => (e _ (s.pair hx hy)).symm),fun b => ?_⟩
  apply Test.borel (P:=B.Mark I J K b)
  apply ((t.test b).and (v.test b)).on_chart (B.markD _ _ (V.const _) (Num.const _) (V.root M))
  intro x
  exact Local.inter.symm.trans (Local.congr (fun y hy => (e _ (s.pair x.property hy)).symm))

theorem classify_union (ad : AD M) (G : M.obj)
    (t : ∀ i : N M, B.Classified I J (read M G i.v))
    (e : ∀ z, M.mem z B.Y → (M.mem z H ↔ ∃ i : N M, M.mem z (read M G i.v))) :
    B.Classified I J H := by
  let T := fun x (i : N M) => B.Sec I (read M G i.v) x
  have d (x) : IU8111DC.FamilyD (T x) := fun n y =>
    B.secD I ((V.const G).rd n.v) (V.const _) y
  refine ⟨fun x hx => (bp_union s.second ad (d x) (fun i => (t i).1 x hx)).congr
    (fun y hy => (e _ (s.pair hx hy)).symm),fun b => ?_⟩
  let L := fun a x => ∃ i : N M, B.Mark I J (read M G i.v) a x
  have l : IU8111DC.FamilyD L := by
    intro Δ W i x n v
    apply D.exN
    exact B.markD _ _ ((V.const G).rd (Num.norm (V.last _)).v) n.up v.up
  have w (a) : Test (B.block I).chart (L a) :=
    test_ex (fun n v => B.markD _ _ ((V.const G).rd n.v) (Num.const _) v) (fun i => (t i).test a)
  have g : Test (B.block I).chart (fun x => ∀ a, (B.block J).Ref a b →
      ∃ c, (B.block J).Ref c a ∧ L c x) := by
    apply test_all
    · intro Δ W i x n v
      apply D.imp ((B.block J).refD n (Num.const _))
      apply D.exN
      let j := Num.norm (V.last W)
      exact ((B.block J).refD j n.up).and (l j v.up)
    intro a
    exact (test_const _ _).imp (test_ex
      (fun n v => ((B.block J).refD n (Num.const _)).and (l n v))
      (fun c => (test_const _ _).and (w c)))
  apply Test.borel (P:=B.Mark I J H b)
  apply g.on_chart (B.markD _ _ (V.const _) (Num.const _) (V.root M))
  intro x
  exact (local_union (b:=b) s.second ad (d x.val) (fun i => (t i).1 _ x.property)).symm.trans
    (Local.congr (fun y hy => (e _ (s.pair x.property hy)).symm))

theorem classify (ad : AD M) (h : B.chart.Borel (B.chart.test U)) :
    B.Classified I J U :=
  B.borel_induction (B.classifiedD I J) (fun _ _ => s.classify_eq)
    (fun _ => s.classify_open ad) (fun _ _ => s.classify_neg ad)
    (fun _ _ _ => s.classify_inter) (fun G _ => s.classify_union ad G) h

end Divides
end ProductSpace
end IU8101.FO
