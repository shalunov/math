import IU8101PUnique
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {B : Chart M} {f g h : M.obj → M.obj}

def Levels (B : Chart M) (f : M.obj → M.obj) :=
  ∀ i : N M, B.Borel (fun x => M.mem i.v (f (B.addr x)))

theorem levelsD (X Dm I : M.obj) {F : Γ → M.obj → M.obj}
    (v : V A.up.up.up.up (fun z => F z.1.1.1.1 z.2)) :
    D A (fun t => Levels (piChart M X Dm I) (F t)) := by
  apply D.allN
  exact piBorelD X Dm (P:=fun (z : Γ × M.obj) x => M.mem (asN M z.2).v (F z.1 x))
    (V.const _) ((Num.norm (V.last A)).v.up.up.up.mem v)

theorem Levels.atLevel (a : Levels B f) (v : Internal M f) (i : N M) :
    Test B (fun z => M.mem i.v (f z)) :=
  test_of_borel ((V.const _).mem (v (V.root M))) (a i)

theorem levels_const (B : Chart M) (c : M.obj) : Levels B (fun _ => c) :=
  fun _ => (test_const _ _).borel

theorem Levels.equal (a : Levels B f) (e : ∀ x : B.X, f (B.addr x) = g (B.addr x)) :
    Levels B g := by
  intro i
  simp only [←e]
  exact a i

theorem test_or {P Q : M.obj → Prop} (p : Test B P) (q : Test B Q) :
    Test B (fun z => P z ∨ Q z) :=
  (p.neg.imp q).congr (fun _ => by tauto)

theorem as_num {c y : M.obj} (a : M.mem c (NumberCuts M)) (b : M.mem y c) : M.mem y M.omega :=
  ((positiveQ_spec _).mp (((numerical_cut_spec _).mp a).1 y b)).1

theorem Levels.add (a : Levels B f) (b : Levels B g) (v : Internal M f) (w : Internal M g)
    (c : ∀ x : B.X, M.mem (f (B.addr x)) (NumberCuts M))
    (d : ∀ x : B.X, M.mem (g (B.addr x)) (NumberCuts M)) :
    Levels B (fun z => CutAdd M (f z) (g z)) := by
  intro i
  let P := fun z => ∃ j : N M, M.mem j.v (f z) ∧ ∃ k : N M, M.mem k.v (g z) ∧
    QLt (qRead M i.v) (qOp false (qRead M j.v) (qRead M k.v))
  have y : Test B P := by
    apply test_ex
    · intro Δ W j x n u
      apply D.and (n.v.mem (v u))
      apply D.exN
      have k := Num.norm (V.last W)
      exact (k.v.mem (w u.up)).and (dQOpLt false (V.const _) n.v.up k.v)
    intro j
    apply (a.atLevel v j).and
    apply test_ex
    · exact fun k u => (k.v.mem (w u)).and (dQOpLt false (V.const _) (V.const _) k.v)
    exact fun k => (b.atLevel w k).and (test_const _ _)
  have r := (test_const B (M.mem i.v (PositiveQ M))).and
    (test_or (a.atLevel v i) (test_or (b.atLevel w i) y))
  apply Test.borel (P:=fun z => M.mem i.v (CutAdd M (f z) (g z)))
  apply r.on_chart ((V.const _).mem (vCutOp false (v (V.root M)) (w (V.root M))))
  intro x
  rw [cutOp_spec]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,m,k,l,h⟩
    exact ⟨_,m,_,l,h⟩
  rintro ⟨j,m,k,l,h⟩
  exact ⟨⟨j,as_num (c x) m⟩,m,⟨k,as_num (d x) l⟩,l,h⟩

theorem Levels.subset (a : Levels B f) (b : Levels B g) (v : Internal M f) (w : Internal M g)
    (c : ∀ x : B.X, M.mem (f (B.addr x)) (NumberCuts M)) :
    Test B (fun z => M.sub (f z) (g z)) := by
  have t : Test B (fun z => ∀ i : N M, M.mem i.v (f z) → M.mem i.v (g z)) :=
    test_all (fun i u => (i.v.mem (v u)).imp (i.v.mem (w u)))
      (fun i => (a.atLevel v i).imp (b.atLevel w i))
  apply t.on_chart
  · apply D.all
    exact ((V.last _).mem (v (V.root M).up)).imp ((V.last _).mem (w (V.root M).up))
  exact fun x => ⟨fun r y e => r ⟨y,as_num (c x) e⟩ e,fun r _ => r _⟩

theorem cut_difference {A B T : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M))
    (m : M.sub A (CutOne M)) (k : M.sub B (CutOne M)) (e : T = CutAdd M A B) (q : QPos M) :
    cutHas A q ↔ ¬ M.sub T (CutAdd M (RationalCut M q) B) := by
  subst T
  have j := rationalCut_mem q
  constructor
  · intro h l
    have s : M.sub (RationalCut M q) A := by
      intro y u
      obtain ⟨t,w⟩ := (rationalCut_spec _ _).mp u
      have z := numerical_cut_down a h w
      rwa [cutHas,qCode_read t] at z
    have d := cut_add_mono j b a b s (fun _ t => t)
    have eq := bounded_cancel a j b m (fun y g => m y (s y g)) k (M.ext _ _ fun y => ⟨l y,d y⟩)
    rw [eq] at h
    exact qLt_irrefl q ((rationalCut_has _ _).mp h)
  intro l
  by_contra h
  apply l
  apply cut_add_mono a b j b _ (fun _ t => t)
  intro y u
  have g := ((numerical_cut_spec _).mp a).1 _ u
  have z : cutHas A (qRead M y) := by rwa [cutHas,qCode_read g]
  apply (rationalCut_spec _ _).mpr
  refine ⟨g,?_⟩
  rcases q_trichotomy (qRead M y) q with t|t|t
  · exact t
  · exact (h ((numerical_cut_congr a t).mp z)).elim
  exact (h (numerical_cut_down a z t)).elim

theorem Levels.diff (a : Levels B f) (b : Levels B g) (v : Internal M f) (w : Internal M g)
    (u : Internal M h)
    (c : ∀ x : B.X, M.mem (h (B.addr x)) (NumberCuts M) ∧ M.sub (h (B.addr x)) (CutOne M))
    (d : ∀ x : B.X, M.mem (g (B.addr x)) (NumberCuts M) ∧ M.sub (g (B.addr x)) (CutOne M))
    (e : ∀ x : B.X, f (B.addr x) = CutAdd M (h (B.addr x)) (g (B.addr x))) :
    Levels B h := by
  intro i
  by_cases y : M.mem i.v (PositiveQ M)
  · let q := qRead M i.v
    have l := (levels_const B (RationalCut M q)).add b (fun _ => V.const _) w
      (fun _ => rationalCut_mem q) (fun x => (d x).1)
    have r := a.subset l v (fun z => vCutOp false (V.const _) (w z)) (fun x => by
      rw [e];exact cutAdd_mem (c x).1 (d x).1)
    apply Test.borel (P:=fun z => M.mem i.v (h z))
    apply r.neg.on_chart ((V.const _).mem (u (V.root M)))
    intro x
    have t := cut_difference (c x).1 (d x).1 (c x).2 (d x).2 (e x) q
    rw [cutHas,qCode_read y] at t
    exact t.symm
  apply Test.borel (P:=fun z => M.mem i.v (h z))
  apply (test_const B False).on_chart ((V.const _).mem (u (V.root M)))
  exact fun x => iff_of_false id (fun t => y (((numerical_cut_spec _).mp (c x).1).1 _ t))

end IU8101.FO.Probability
