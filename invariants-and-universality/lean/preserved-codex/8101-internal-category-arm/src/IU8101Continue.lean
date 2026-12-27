import IU8101ContinuationLimit

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

/-- Pointwise continuation. Only this tuple is lifted. -/
theorem continue_prefix (ad : AD M) (p : CBER M X Dm C R E)
    (g : GDelta M X Dm W O) (l : BoxTable M X Dm O L)
    (ht : M.mem t (Q M X E M.omega)) (k : Passes M X Dm C E W L h t)
    (hx : M.mem x (Part M X (initial M h.v)))
    (e : q M X E (initial M h.v) x = rest M (initial M h.v) t)
    (w : Good M X Dm C W h x) :
    ∃ z, M.mem z (Part M X M.omega) ∧ q M X E M.omega z = t ∧
      M.mem z W ∧ rest M (initial M h.v) z = x := by
  obtain ⟨a,_,F,ha,r,_,f⟩ := fixed_tuple_windows ad p ht
  let D : Plan M := ⟨X,Dm,C,E,W,L,t,a,F,h⟩
  have b : D.Ready ad R O := by
    refine ⟨p,g,l,ha,r,fun n => ?_,k⟩
    have u := (f 0 n).1.2.1
    rwa [window_zero] at u
  obtain ⟨j,v⟩ := (b.lists_iff h x).mp ⟨hx,e⟩
  have m : D.atState (cp h j) = x := by
    unfold Plan.atState
    rwa [lo_cp,hi_cp]
  have s : D.Sound (cp h j) := by
    unfold Plan.Sound
    rw [lo_cp,m]
    exact ⟨refl _,hx,e,w⟩
  have u := b.limit s
  rwa [lo_cp,m] at u

theorem good_borel (ad : AD M) (p : Codes M X Dm C R)
    (g : GDelta M X Dm W O) (h : N M) :
    Test (head M X Dm C h).chart (Good M X Dm C W h) :=
  (full_split p (split_tail h)).positive_test ad g.borel

def Admits (M : Model.{u}) (X Dm C E W : M.obj) (h : N M) (t : M.obj) :=
  ∃ x, M.mem x (Part M X (initial M h.v)) ∧
    q M X E (initial M h.v) x = t ∧ Good M X Dm C W h x

theorem admitsD (X Dm C E W : M.obj) (h : N M) {t : Γ → M.obj} (v : V A t) :
    D A (fun z => Admits M X Dm C E W h (t z)) := by
  apply D.ex
  let x := V.last A
  exact (x.mem (V.const _)).and (((qV (V.const _) (V.const _) (V.const _) x).eq v.up).and
    (goodD _ _ _ _ (Num.const _) x))

theorem admits_test (ad : AD M) (p : CBER M X Dm C R E)
    (g : GDelta M X Dm W O) (h : N M) :
    Test (head M X Dm C h).chart (fun x =>
      Admits M X Dm C E W h (q M X E (initial M h.v) x)) := by
  let B := head M X Dm C h
  let I := initial M h.v
  let V₀ := cut B.chart (Good M X Dm C W h)
  have e := good_borel ad p.codes g h
  have o : B.chart.Borel (B.chart.test V₀) := fun S σ => ⟨_,e.2 S σ,fun _ => Iff.rfl⟩
  have a : M.sub I (initial M h.v) := fun _ r => r
  have w := saturation_test ad p a ((bounded_chart p.codes a _).mpr o)
  have t := test_of_borel (C:=B.chart) w.1 ((bounded_chart p.codes a _).mp w.borel)
  apply t.on_chart (admitsD _ _ _ _ _ _ (qV (V.const _) (V.const _) (V.const _) (V.root M)))
  intro z
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  exact and_congr eq_comm (cut_iff B.chart e.1 ⟨y,hy⟩)
end Category
end IU8101.FO
