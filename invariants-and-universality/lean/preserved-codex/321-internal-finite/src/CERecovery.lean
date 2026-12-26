import CECopy
import CEPowers
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {T u Q J G P r s w v : M.obj} {i j : Tag M T u}
variable (S : System M T u Q J G P)
include S
theorem System.finite (i j : Tag M T u) :
    ∃ A, Small M A ∧ ∀ r, M.mem r A ↔ allowed M P i j r := by
  have d : D (base M) (allowed M P i j) := by unfold allowed; ob
  obtain ⟨A,e⟩ := sep (M.power (prod M (kern M Q i) (kern M Q j))) d
  exact ⟨A,((S.quotient i).finite.product (S.quotient j).finite).power.down
    fun _ h => ((e _).mp h).1,fun r => (e r).trans
      ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr (S.iso h).typed,h⟩⟩⟩

theorem System.pull_unique
    (h : M.sub r (prod M (kern M Q i) (kern M Q j)))
    (k : M.sub s (prod M (kern M Q i) (kern M Q j)))
    (e : pull M i.X.car j.X.car (kern M G i) (kern M G j) r =
      pull M i.X.car j.X.car (kern M G i) (kern M G j) s) : r = s := by
  apply M.ext; intro z
  by_cases p : M.mem z (prod M (kern M Q i) (kern M Q j))
  · obtain ⟨x,y,hx,hy,rfl⟩ := (mem_prod _ _ _).mp p
    obtain ⟨a,ha,rfl⟩ := (S.quotient i).onto x hx
    obtain ⟨b,hb,rfl⟩ := (S.quotient j).onto y hy
    have u := at_pull i.X.car j.X.car (kern M G i) (kern M G j) r a b
    rw [e,at_pull,and_iff_right ha,and_iff_right hb,and_iff_right ha,and_iff_right hb] at u
    exact u.symm
  · exact iff_of_false (fun m => p (h _ m)) (fun m => p (k _ m))

theorem System.testIso
    (h : Iso M (kern M Q i) (kern M Q j) (kern M J i) (kern M J j) r) :
    ∃ w v, Presents i.X w ∧ Presents j.X v ∧
      joint M i.X.n.v j.X.n.v w v =
        pull M i.X.car j.X.car (kern M G i) (kern M G j) r ∧
      (OriginalRule M G P i j w v ↔ allowed M P i j r) := by
  have p := iso_pull (S.quotient i) (S.quotient j) h
  have sat : Saturated M (kern M (pullK M T Q G) i) (kern M (pullK M T Q G) j)
      (pull M i.X.car j.X.car (kern M G i) (kern M G j) r) := by
    rw [pullK_at,pullK_at]; exact pull_sat (S.quotient i) (S.quotient j) _
  obtain ⟨w,v,l,m,k,a⟩ := S.convert.testIso p sat
  refine ⟨w,v,l,m,k,?_⟩
  rw [← S.raw l m,a,S.pullP_at]
  refine ⟨?_,fun d => ⟨r,d,rfl⟩⟩
  rintro ⟨s,hs,t⟩
  rwa [S.pull_unique h.typed (S.iso hs).typed t]

theorem System.recover (i : Tag M T u) :
    let q := pull M i.X.car i.X.car (kern M G i) (kern M G i) (diag M (kern M Q i))
    Kernel i.X q ∧ (∃ w v, Presents i.X w ∧ Presents i.X v ∧
      joint M i.X.n.v i.X.n.v w v = q ∧ OriginalRule M G P i i w v) ∧
    ∀ w v, Presents i.X w → Presents i.X v → OriginalRule M G P i i w v →
      Refl M i.X.car (joint M i.X.n.v i.X.n.v w v) →
      M.sub (joint M i.X.n.v i.X.n.v w v) q := by
  obtain ⟨w,v,p,q,t,h⟩ := S.testIso (S.iso (S.id i))
  refine ⟨pull_kernel (S.quotient i) (S.iso (S.id i)),
    ⟨w,v,p,q,t,h.mpr (S.id i)⟩,?_⟩
  intro w v p q a b
  have z := S.convert.recoverKernel (S.convert.covers.mp ((S.raw p q).mpr a)) b
  rwa [pullK_at] at z

theorem System.principal (i : Tag M T u) (p : Presents i.X w) (ha : M.mem a (kern M Q i)) :
    ∃ d, M.mem d i.X.car ∧ ∀ z : Real M,
      (M.atPair (kern M J i)
        (M.ordered a (read M (kern M G i) (col M i.X.n.v w z.v))) a ↔
        ∀ k, M.mem k d → M.mem z.v (read M w k)) := by
  have m := S.quotient i
  obtain ⟨b,hb,rfl⟩ := m.onto _ ha
  have e := pull_kernel m (S.iso (S.id i))
  obtain ⟨d,hd,t⟩ := e.intersections p hb
  refine ⟨d,hd,fun z => ?_⟩
  have hz : M.mem (col M i.X.n.v w z.v) i.X.car := p.2 ▸ (in_shape _ _).2.2.2 _ z.sub
  rw [← t z,m.law _ _ hb hz,e.above hb hz,pull_diag m hb (i.X.inf hb hz)]

theorem System.distinguish (i : Tag M T u) (hx : M.mem x (kern M Q i))
    (hy : M.mem y (kern M Q i)) :
    x = y ↔ ∀ a, M.mem a (kern M Q i) →
      (M.atPair (kern M J i) (M.ordered a x) a ↔ M.atPair (kern M J i) (M.ordered a y) a) := by
  constructor
  · rintro rfl _ _; exact Iff.rfl
  have m := S.quotient i
  obtain ⟨b,hb,rfl⟩ := m.onto _ hx
  obtain ⟨c,hc,rfl⟩ := m.onto _ hy
  intro h
  have e := pull_kernel m (S.iso (S.id i))
  rw [← pull_diag m hb hc,← e.same hb,e.separate hb hc]
  intro a ha
  have g := h _ (m.typed _ ha)
  rw [m.law _ _ ha hb,m.law _ _ ha hc] at g
  rw [e.above ha hb,e.above ha hc,pull_diag m ha (i.X.inf ha hb),pull_diag m ha (i.X.inf ha hc)]
  exact g

end CE321
