import IU8101ChartRange

/-! Restriction to the genuine image. A partial map into another chart
is used only where its output is a chart address. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {C B : Chart M} {P Q : M.obj → Prop}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

theorem Test.on_chart (p : Test C P) (d : D (base M) Q)
    (e : ∀ x, P (C.addr x) ↔ Q (C.addr x)) : Test C Q := by
  apply test_of_borel d
  exact Eq.mp (congrArg C.Borel (funext fun x => propext (e x))) p.borel

theorem cutV {Γ : Type u} {A : Ctx M Γ} {T : Γ → M.obj → Prop}
    (C : Chart M) (h : D A.up.up (fun v => T v.1.1 v.2)) : V A (fun a => cut C (T a)) := by
  unfold cut Chart.part
  apply V.pick (V.const _)
  apply D.all
  exact ((V.last _).mem (V.last _).up).iff (((V.last _).mem (V.const C.box)).and h)

theorem pull {f : M.obj → M.obj} (p : Test C P) (v : DefMap M f)
    (range : ∀ x, P (C.addr x) → ∃ y, f (C.addr x) = B.addr y)
    (opens : ∀ E, M.sub E B.box → B.IsOpen (B.test E) →
      Test C (fun z => P z ∧ M.mem (f z) E))
    (E : M.obj) (b : B.Borel (B.test E)) :
    Test C (fun z => P z ∧ M.mem (f z) E) := by
  let F (A : M.obj) := cut C (fun z => P z ∧ M.mem (f z) A)
  have d (A : M.obj) := p.1.and ((v (V.root M)).mem (V.const A))
  have h (A : M.obj) : M.sub (F A) C.box := cut_sub C (d A)
  have k (A : M.obj) (x : C.X) :
      C.test (F A) x ↔ P (C.addr x) ∧ M.mem (f (C.addr x)) A := cut_iff C (d A) x
  have fV {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} (u : V A a) :
      V A (fun z => F (a z)) := by
    apply cutV
    have pp : D A.up.up (fun z => P z.2) := by
      apply D.pull (B:=A.up.up) (r:=fun z => z.2) p.1
      intro t ht
      rcases ht with rfl|⟨w,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,.inr ⟨_,A.param w,rfl⟩,rfl⟩
    exact pp.and ((v (V.last _)).mem u.up.up)
  refine ⟨d E,fun S σ => ⟨h E,?_⟩⟩
  obtain ⟨T,s⟩ := sep (M.power B.box) ((fV (V.root M)).mem (V.const S))
  have toS (A) (a : B.Has T A) : C.Has S (F A) := ⟨h A,((s A).mp a.2).2⟩
  have toT (A) (a : M.sub A B.box) (z : M.mem (F A) S) : M.mem A T :=
    (s A).mpr ⟨(M.power_spec _ _).mpr a,z⟩
  have t : B.Sigma T := by
    constructor
    · exact fun A a o => toT A a ((opens A a o).2 S σ).2
    · intro A a H u e
      apply toT H u
      have nd := (d A).neg
      have nh : C.Has S (cut C (fun z => ¬ (P z ∧ M.mem (f z) A))) :=
        ⟨cut_sub C nd,σ.negate _ (toS _ a) _ (cut_sub C nd) fun x =>
          (cut_iff C nd x).trans (not_congr (k A x).symm)⟩
      apply σ.inter _ _ (p.2 S σ) nh _ (h H)
      intro x
      rw [k,cut_iff _ p.1,cut_iff _ nd]
      apply and_congr_right
      intro w
      obtain ⟨y,l⟩ := range x w
      rw [l,and_iff_right w]
      exact e y
    · intro A H a u K r e
      apply toT K r
      apply σ.inter _ _ (toS _ a) (toS _ u) _ (h K)
      intro x
      rw [k,k,k]
      by_cases w : P (C.addr x)
      · obtain ⟨y,l⟩ := range x w
        rw [l,and_iff_right w,and_iff_right w,and_iff_right w]
        exact e y
      simp only [w,false_and]
    · intro G a H u e
      apply toT H u
      obtain ⟨J,j⟩ := IU641.FO.seq_exists (x:=fun i : N M => F (read M G i.v))
        (fV ((V.const G).rd (Num.norm (V.root M)).v))
      apply σ.union J _ _ (h H)
      · intro x
        rw [k]
        constructor
        · rintro ⟨w,m⟩
          obtain ⟨y,l⟩ := range x w
          rw [l] at m
          obtain ⟨i,z⟩ := (e y).mp m
          exact ⟨i,by rw [IU641.FO.seq_read j,k,l]; exact ⟨w,z⟩⟩
        · rintro ⟨i,z⟩
          rw [IU641.FO.seq_read j,k] at z
          obtain ⟨w,m⟩ := z
          obtain ⟨y,l⟩ := range x w
          rw [l] at m ⊢
          exact ⟨w,(e y).mpr ⟨i,m⟩⟩
      · intro i
        rw [IU641.FO.seq_read j]
        exact toS _ (a i)
  obtain ⟨H,u,e⟩ := b T t
  apply σ.inter _ _ (toS _ u) (toS _ u) _ (h E)
  intro x
  change C.test (F E) x ↔ _
  rw [k,k,and_self]
  apply and_congr_right
  intro w
  obtain ⟨y,l⟩ := range x w
  rw [l]
  exact (e y).symm

end IU8101.FO
