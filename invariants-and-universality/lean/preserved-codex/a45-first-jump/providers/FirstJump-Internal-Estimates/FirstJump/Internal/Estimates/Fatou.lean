import FirstJump.Internal.Estimates.Content

/-! Open-event Fatou in a model. A clopen subevent sees only finitely
many prefixes, by *internal* compactness. No dominated-convergence
theorem on the ambient set of model reals is used. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open Dyad IU8111 RR.Internal

def InModel (a : Real M → Real M) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun z => a (x z))

def PrefixContinuous (a : Real M → Real M) :=
  ∀ x n, ∃ m, ∀ y, Agree x y m → Agree (a x) (a y) n

structure OpenEvent (B : Real M → Real M → Prop) : Prop where
  region : ∀ {Γ : Type u} {A : Ctx M Γ} {v x : Γ → Real M},
    RV A v → RV A x → D A (fun z => B (v z) (x z))
  neighborhood : ∀ v x, B v x → ∃ i, ∀ u y, Agree v u i → Agree x y i → B u y

variable {a : Real M → Real M} {B : Real M → Real M → Prop}
    {v : N M → Real M → Real M} {P : Real M → Prop} {m : N M}

def stable (a : Real M → Real M) (B : Real M → Real M → Prop) (i : N M) (x : Real M) :=
  ∀ y u, Agree x y i → Agree (a y) u i → B u y

theorem stableD (d : InModel a) (h : OpenEvent B) : ChoiceDef M (stable a B) := by
  intro Γ A i x t r
  unfold stable
  apply D.allR
  apply D.allR
  let y := RV.view (V.last A)
  let w := RV.view (V.last A.up)
  exact (agreeD r.up.up y.up t.up.up).imp
    ((agreeD (d y.up) w t.up.up).imp (h.region w y.up))

theorem stable_at (c : PrefixContinuous a) (h : OpenEvent B) (x : Real M) (b : B (a x) x) :
    ∃ i, stable a B i x := by
  obtain ⟨i,t⟩ := h.neighborhood _ _ b
  obtain ⟨j,g⟩ := c x i
  refine ⟨plus j i,fun y u e f => t _ _ ?_ (e.mono (leQ _ _))⟩
  exact fun k r => (g y (e.mono (leP _ _)) k r).trans (f k (tll r (leQ _ _)))

theorem on_compact (d : InModel a) (c : PrefixContinuous a) (h : OpenEvent B)
    (r : Region M P) (l : Local m P) (s : ∀ x, P x → B (a x) x)
    (t : ∀ i x, Agree (a x) (v i x) i) :
    ∃ j, ∀ i, j ≤ i → ∀ x, P x → B (v i x) x := by
  let H := fun i x => m ≤ i ∧ (P x → stable a B i x)
  have z : ChoiceDef M H := fun i x => ((Num.const _).le i).and
    ((r x).imp (stableD d h i x))
  have loc (i) : Local i (H i) := fun x y e g => ⟨g.1,fun p w u f =>
    g.2 (l y x (fun b k => (e b (tll k g.1)).symm) p) w u
      (fun b k => (e b k).trans (f b k))⟩
  have monoH (i j) (e : i ≤ j) (x) (g : H i x) : H j x :=
    ⟨ll g.1 e,fun p w u b k => g.2 p w u (b.mono e) (k.mono e)⟩
  have all (x) : ∃ i, H i x := by
    by_cases p : P x
    · obtain ⟨j,o⟩ := stable_at c h x (s x p)
      exact ⟨plus m j,leP _ _,fun _ y u e f => o y u (e.mono (leQ _ _)) (f.mono (leQ _ _))⟩
    exact ⟨m,refl _,fun w => (p w).elim⟩
  obtain ⟨j,o⟩ := bounded_stage z loc monoH all
  exact ⟨j,fun i e x p => (o x).2 p x _ (fun _ _ => rfl) ((t i x).mono e)⟩

/-- Stage majorization is required only at finite vertices. Q may be any
event, for example the subgraph of a representative. -/
theorem fatou {Q : N M → Real M → Prop} {F : N M → Dyad M} {r c : N M} {b : Dyad M}
    (d : InModel a) (w : PrefixContinuous a) (h : OpenEvent B)
    (t : ∀ i x, Agree (a x) (v i x) i)
    (e : ∀ i, NullSet (fun x => B (v i x) x ∧ ¬Q i x))
    (f : ∀ i, Ceiling (Q i) (F i)) (valid : InternalSeq F) (s : Steps r c F)
    (under : Under r c F b) : Ceiling (fun x => B (a x) x) b := by
  have reg : Region M (fun x => B (a x) x) := fun x => h.region (d x) x
  have op : Overt (fun x => B (a x) x) := by
    intro x g
    obtain ⟨i,y⟩ := stable_at w h x g
    exact ⟨i,fun z l => y z _ l (fun _ _ => rfl)⟩
  obtain ⟨E,z⟩ := solo_open reg op
  obtain ⟨j,u⟩ := under.later valid s
  intro k
  refine ⟨E,fun x => (z x).mpr,fun n => ?_⟩
  obtain ⟨i,o⟩ := on_compact d w h (stageR E 0 n) (stageL E 0 n)
    (fun x p => (z x).mp (stage_open _ p)) t
  have error : NullSet (fun x => stage E 0 n x ∧ ¬Q (plus i j) x) :=
    fun y => (e _ y).sub (fun x g => ⟨o _ (leP _ _) x g.1,g.2⟩)
  exact le_le (cap_ae (stageR _ _ _) (stageL _ _ _) (f _) error)
    (le_le (le_of (u _ (leQ _ _))) (add_right _ _))

end FirstJump.Internal.Estimates
