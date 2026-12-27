import IU8101Opposite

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

variable {P : M.obj → Prop} {W' O' L' : M.obj}
theorem event_of (p : Codes M X Dm C R) (h : N M) (d : D (base M) P)
    (b : Test (head M X Dm C h).chart (fun x => P (q M X E (initial M h.v) x))) :
    ∃ H, HeadBorel M X Dm E h H ∧
      ∀ x, M.mem x (Q M X E (initial M h.v)) → (M.mem x H ↔ P x) := by
  obtain ⟨H,u⟩ := sep (Q M X E (initial M h.v)) d
  have l (x) (hx : M.mem x (Q M X E (initial M h.v))) : M.mem x H ↔ P x :=
    (u x).trans (and_iff_right hx)
  refine ⟨H,⟨fun _ a => ((u _).mp a).1,?_⟩,l⟩
  apply (bounded_chart p (I:=initial M h.v) (n:=h) (fun _ k => k) _).mpr
  intro S σ
  obtain ⟨Z,k,e⟩ := b.borel S σ
  exact ⟨Z,k,fun x => (e x).trans (l _ (q_mem x.property)).symm⟩

def Agrees (M : Model.{u}) (X Dm C E : M.obj) (h : N M) (P : M.obj → Prop) (H : M.obj) :=
  Covered M X Dm C E (fun t => ¬ (P t ↔ M.mem (rest M (initial M h.v) t) H))

theorem two_sided (ad : AD M) (p : CBER M X Dm C R E) (e : TailErgodic M X Dm E h)
    (w : Witness M X Dm C W O L (Lift M X E P))
    (v : Witness M X Dm C W' O' L' (Lift M X E (fun t => ¬ P t))) :
    ∃ H H', HeadBorel M X Dm E h H ∧ HeadBorel M X Dm E h H' ∧
      (∀ t, M.mem t H → ¬ M.mem t H') ∧ Agrees M X Dm C E h P H ∧
      (Meager M X Dm C M.omega (Lift M X E P) → Cylinder M X Dm C E h H) := by
  let A₀ := Admits M X Dm C E W h
  let A₁ := Admits M X Dm C E W' h
  have b := admits_test ad p w.1 h
  have c := admits_test ad p v.1 h
  have d : D (base M) A₀ := admitsD _ _ _ _ _ _ (V.root M)
  have f : D (base M) A₁ := admitsD _ _ _ _ _ _ (V.root M)
  obtain ⟨H,k,r⟩ := event_of p.codes h d b
  obtain ⟨K,l,s⟩ := event_of p.codes h f c
  obtain ⟨Z,m,j⟩ := event_of p.codes h (d.neg.and f.neg) (b.neg.and c.neg)
  have i : Cylinder M X Dm C E h Z :=
    ⟨m,(neither ad p h w v).mono (fun _ hz z => (j _ (q_mem hz)).mp z)⟩
  refine ⟨H,K,k,l,fun t a₀ a₁ => opposite ad p e w v
    ((r _ (k.1 _ a₀)).mp a₀) ((s _ (l.1 _ a₁)).mp a₁),?_,fun t => ?_⟩
  · have u := (failed_cover ad p w.1 w.2.1 e).union (failed_cover ad p v.1 v.2.1 e)
    apply (u.union i.covered).mono
    intro t ht z
    have a := rest_Q (prefix_sub h) ht
    apply byContradiction
    intro b₀
    have o := not_or.mp b₀
    have g := not_or.mp o.1
    apply z
    rw [r _ a]
    constructor
    · intro u₀
      apply byContradiction
      intro u₁
      apply o.2
      apply (j _ a).mpr
      exact ⟨u₁,fun a₁ => realize ad p v ht (not_not.mp g.2) a₁ u₀⟩
    exact realize ad p w ht (not_not.mp g.1)
  exact ⟨k,(admits_small ad p e w t).mono (fun _ hz z => (r _ (q_mem hz)).mp z)⟩

theorem head_recovery (ad : AD M) (p : CBER M X Dm C R E) (e : TailErgodic M X Dm E h)
    (d : Definable (M:=M) P) (b : (full M X Dm C).BP (Lift M X E P)) :
    ∃ H, HeadBorel M X Dm E h H ∧ Agrees M X Dm C E h P H ∧
      (Meager M X Dm C M.omega (Lift M X E P) → Cylinder M X Dm C E h H) := by
  have u : Definable (M:=M) (Lift M X E P) := fun x =>
    d (qV (V.const _) (V.const _) (V.const _) x)
  obtain ⟨_,_,_,w⟩ := witness ad p.codes u b
  obtain ⟨_,_,_,v⟩ := witness ad p.codes u.neg b.neg
  obtain ⟨H,_,k,_,_,r,t⟩ := two_sided ad p e w v
  exact ⟨H,k,r,t⟩

def Measurable (M : Model.{u}) (X Dm C E U : M.obj) :=
  let B := full M X Dm C
  ∃ A₀, M.sub A₀ B.Y ∧ B.Open (fun x => M.mem x A₀) ∧
    B.Small (Diff (M:=M) (Lift M X E (fun t => M.mem t U)) (fun x => M.mem x A₀))

def AllCovered (M : Model.{u}) (X Dm C E : M.obj) :=
  ∀ U, M.sub U (Q M X E M.omega) →
    Meager M X Dm C M.omega (Lift M X E (fun t => M.mem t U)) →
    Covered M X Dm C E (fun t => M.mem t U)

theorem category_positive (ad : AD M) (p : CBER M X Dm C R E) (e : TailErgodic M X Dm E h) :
    AllCovered M X Dm C E ∧
    ∀ U, M.sub U (Q M X E M.omega) → Measurable M X Dm C E U →
      ∃ H, HeadBorel M X Dm E h H ∧ Agrees M X Dm C E h (fun t => M.mem t U) H := by
  have g : (full M X Dm C).Valid := ⟨fun _ k => k,_,p.codes⟩
  constructor
  · intro U _ t
    have b : (full M X Dm C).BP (Lift M X E (fun t => M.mem t U)) :=
      fun a => ⟨a,ref_self _ _,.inr (t.mono (fun _ _ l => not_not.mp l.2))⟩
    obtain ⟨H,_,r,k⟩ := head_recovery ad p e (P:=fun t => M.mem t U)
      (fun x => x.mem (V.const _)) b
    apply (Covered.union r (k t).covered).mono
    intro z _ u
    exact or_iff_not_imp_left.mpr (fun l => (not_not.mp l).mp u)
  intro U _ b
  obtain ⟨_,_,o,t⟩ := b
  obtain ⟨H,k,v,_⟩ := head_recovery ad p e (P:=fun t => M.mem t U)
    (fun x => x.mem (V.const _)) (bp_of_approx g o t)
  exact ⟨H,k,v⟩
end Category
end IU8101.FO
