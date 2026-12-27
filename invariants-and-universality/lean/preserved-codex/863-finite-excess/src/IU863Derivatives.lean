import IU863Chart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Chart
variable {K P Q B H : M.obj} {C E a b : Real M}

/-- A neighborhood contains another point of this same residual set. -/
def Crowded (C E : Real M) (P : M.obj) (a : Real M) :=
  ∀ n, ∃ b : Real M, M.mem b.v P ∧ b.v ≠ a.v ∧ Near C E a b n
def Deriv (C E : Real M) (P Q : M.obj) :=
  ∀ z, M.mem z Q ↔ M.mem z P ∧ Crowded C E P (view M z)
def Meet (M : Model.{u}) (K B Q : M.obj) :=
  ∀ z, M.mem z Q ↔ M.mem z K ∧ ∀ P, M.mem P B → M.mem z P
def System (C E : Real M) (K H : M.obj) :=
  (∀ P Q, M.mem P H → Deriv C E P Q → M.mem Q H) ∧
  (∀ B Q, M.sub B H → Meet M K B Q → M.mem Q H)
/-- This inductive closure runs over sets of the model, including all
internal limit intersections, with K the empty intersection. -/
def Stage (C E : Real M) (K P : M.obj) :=
  M.sub P K ∧ ∀ H, System C E K H → M.mem P H

theorem crowdedD (C E : Real M) (p : V A f) (h : RV A x) :
    D A (fun t => Crowded C E (f t) (x t)) := by
  apply D.allN; apply D.exR
  let r := RV.view (V.last A.up)
  exact (r.v.mem p.up.up).and ((D.notEq (r.v.eq h.up.up.v)).and
    (nearD _ _ h.up.up r (Num.norm (V.last _)).up))

theorem derivD (C E : Real M) (p : V A f) (h : V A g) :
    D A (fun t => Deriv C E (f t) (g t)) := by
  apply D.all
  let z := V.last A
  exact (z.mem h.up).iff ((z.mem p.up).and (crowdedD _ _ p.up (RV.view z)))
theorem systemD (C E : Real M) (p : V A f) (q : V A g) :
    D A (fun t => System C E (f t) (g t)) := by
  unfold System Meet Sets.sub
  repeat' first | with_reducible apply derivD C E | fo1
theorem stageD' (C E : Real M) (p : V A f) (q : V A g) :
    D A (fun t => Stage C E (f t) (g t)) := by
  unfold Stage Sets.sub
  repeat' first | with_reducible apply systemD C E | fo1

theorem deriv_exists (C E : Real M) (P : M.obj) : ∃ Q, Deriv C E P Q :=
  sep P (p:=fun z => Crowded C E P (view M z))
    (crowdedD _ _ (V.const _) (RV.view (V.root _)))
theorem meet_exists (M : Model.{u}) (K B : M.obj) : ∃ Q, Meet M K B Q :=
  sep K (p:=fun z => ∀ P, M.mem P B → M.mem z P) (by fo)

theorem Deriv.sub (h : Deriv C E P Q) : M.sub Q P :=
  fun _ v => ((h _).mp v).1

theorem Deriv.mono {U V : M.obj} (h : Deriv C E P Q)
    (k : Deriv C E U V) (r : M.sub P U) : M.sub Q V := by
  intro z d
  obtain ⟨t,v⟩ := (h _).mp d
  refine (k _).mpr ⟨r z t,fun n => ?_⟩
  obtain ⟨a,w,l,e⟩ := v n
  exact ⟨a,r _ w,l,e⟩

theorem Stage.succ (p : Stage C E K P) (h : Deriv C E P Q) : Stage C E K Q :=
  ⟨fun _ e => p.1 _ (h.sub _ e),fun H v => v.1 _ _ (p.2 H v) h⟩
theorem stageMeet (v : ∀ P, M.mem P B → Stage C E K P) (w : Meet M K B Q) :
    Stage C E K Q :=
  ⟨fun _ e => ((w _).mp e).1, fun H h =>
    h.2 _ _ (fun P r => (v P r).2 H h) w⟩

theorem Stage.ind {p : M.obj → Prop} (v : Stage C E K P) (d : D (base M) p)
    (succ : ∀ U V, Stage C E K U → p U → Deriv C E U V → p V)
    (meet : ∀ W V, (∀ U, M.mem U W → Stage C E K U ∧ p U) → Meet M K W V → p V) :
    p P := by
  obtain ⟨L,l⟩ := sep (M.power K) ((stageD' C E (V.const K) (V.root M)).and d)
  have t (U) : M.mem U L ↔ Stage C E K U ∧ p U := by
    rw [l]
    exact ⟨And.right,fun e => ⟨(M.power_spec _ _).mpr e.1.1,e⟩⟩
  suffices System C E K L from ((t _).mp (v.2 _ this)).2
  constructor
  · intro U V m e
    obtain ⟨s,r⟩ := (t _).mp m
    exact (t _).mpr ⟨s.succ e,succ _ _ s r e⟩
  · intro W V m e
    have k := fun U r => (t U).mp (m U r)
    exact (t _).mpr ⟨stageMeet (fun _ r => (k _ r).1) e,meet _ _ k e⟩

/-- No stage lies strictly between a stage and its immediate derivative.
Both inductions quantify only over the internal power set of K. -/
def Gap (C E : Real M) (K P : M.obj) :=
  ∀ U V, Stage C E K U → Deriv C E U V → M.sub U P ∨ M.sub P V

theorem reverse_gap (s : Stage C E K P) (g : Gap C E K P) (d : Deriv C E P Q)
    {U : M.obj} (v : Stage C E K U) : M.sub P U ∨ M.sub U Q := by
  apply v.ind (p:=fun U => M.sub P U ∨ M.sub U Q)
  · unfold Sets.sub; fo
  · intro B W s _ e
    exact (g B W s e).elim (fun t => .inr (e.mono d t)) Or.inl
  · intro W V h e
    by_cases b : ∃ U, M.mem U W ∧ M.sub U Q
    · obtain ⟨U,t,r⟩ := b
      exact .inr (fun _ m => r _ (((e _).mp m).2 U t))
    refine .inl (fun z m => (e _).mpr ⟨?_,fun U t => ?_⟩)
    · exact s.1 z m
    · exact ((h _ t).2.resolve_right (fun a => b ⟨U,t,a⟩)) _ m

theorem stage_gap (v : Stage C E K P) : Gap C E K P := by
  apply v.ind (p:=Gap C E K)
  · unfold Gap Sets.sub
    repeat' first | with_reducible apply stageD' C E | with_reducible apply derivD C E | fo1
  · intro R S' h g d U V s e
    exact (reverse_gap h g d s).elim (fun t => .inr (d.mono e t)) Or.inl
  · intro W V h e U Z s r
    by_cases b : ∃ T, M.mem T W ∧ M.sub T Z
    · obtain ⟨T,t,u⟩ := b
      exact .inr (fun _ m => u _ (((e _).mp m).2 T t))
    refine .inl (fun z m => (e _).mpr ⟨s.1 _ m,fun T t => ?_⟩)
    exact (((h _ t).2 U Z s r).resolve_right (fun j => b ⟨T,t,j⟩)) _ m

theorem comparable (v : Stage C E K P) (w : Stage C E K Q) :
    M.sub P Q ∨ M.sub Q P := by
  obtain ⟨L,l⟩ := deriv_exists C E P
  exact (stage_gap w P L v l).elim Or.inl (fun d => .inr (fun _ e => l.sub _ (d _ e)))

theorem last_stage (C E : Real M) {z : M.obj} (q : M.mem z K) :
    ∃ P, Stage C E K P ∧ M.mem z P ∧ (¬ Crowded C E P (view M z) ∨
      ∀ x, M.mem x P → Crowded C E P (view M x)) := by
  obtain ⟨B,e⟩ := sep (M.power K) ((stageD' C E (V.const K) (V.root M)).and
    ((V.const z).mem (V.root M)))
  obtain ⟨P,h⟩ := meet_exists M K B
  have s := stageMeet (C:=C) (E:=E) (fun _ t => ((e _).mp t).2.1) h
  have t := (h z).mpr ⟨q,fun _ u => ((e _).mp u).2.2⟩
  refine ⟨P,s,t,or_iff_not_imp_left.mpr (fun r => ?_)⟩
  obtain ⟨Q,d⟩ := deriv_exists C E P
  have m := (e Q).mpr ⟨(M.power_spec _ _).mpr (s.succ d).1,
    s.succ d,(d z).mpr ⟨t,not_not.mp r⟩⟩
  exact fun x a => ((d x).mp (((h x).mp a).2 Q m)).2
end Chart

end IU863.Labels
end
