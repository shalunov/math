import IU863Programs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

variable {Γ : Type u} {A : Ctx M Γ}
theorem coded_def {a b : Γ → M.obj} {k : Γ → N M} {P : Γ → Real M → Prop}
    (ha : V A a) (hb : V A b) (hk : Num A k)
    (hp : D A.up (fun z => P z.1 (view M z.2))) :
    D A (fun z => Cover M (a z) (b z) (k z) (P z)) := by
  unfold Cover Budget cost pow2
  simp only [cylinder_iff]
  repeat' first | with_reducible apply D.allR | fo5 |
    with_reducible apply FnV.call | with_reducible apply RV.bit

theorem ae_bind {Γ : Type u} {A : Ctx M Γ} {P : Γ → Real M → Prop}
    (h : D A.up (fun z => P z.1 (view M z.2))) : D A (fun a => AE (P a)) := by
  simp only [ae_iff_coded]
  apply D.allN
  apply D.ex
  apply D.ex
  apply coded_def
  · fr
  · fr
  · fr
  apply D.pull (B:=A.up.up.up.up) (r:=fun z => (z.1.1.1.1,z.2)) h
  intro v hv
  rcases hv with rfl|⟨w,hw,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨w,hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem ae_membership_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ a,
      φ.holds M.mem (push a s) ↔ AE (fun r : Real M => M.mem (degree r) a) := by
  apply D.formula
  apply ae_bind (P:=fun a r => M.mem (degree r) a)
  exact (V.degree (RV.view (V.last _))).mem (V.root M).up

def Cone (P : Real M → Prop) := ∃ b, ∀ x, TLe b x → P x
def Push (f : Real M → M.obj) := ∀ A,
  Cone (fun x => M.mem (f x) A) ↔ AE (fun r : Real M => M.mem (degree r) A)
def DegreeValued (f : Real M → M.obj) := ∀ x, ∃ y : Real M, f x = degree y

theorem Cone.mono {P Q : Real M → Prop} (h : Cone P)
    (u : ∀ x, P x → Q x) : Cone Q := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun x hx => u x (hb x hx)⟩

theorem Cone.both {P Q : Real M → Prop} (h : Cone P) (k : Cone Q) :
    Cone (fun x => P x ∧ Q x) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := k
  exact ⟨join a b,fun x hx =>
    ⟨u x ((join_l _ _).trans hx),v x ((join_r _ _).trans hx)⟩⟩

theorem Cone.some {P : Real M → Prop} (h : Cone P) : ∃ x, P x := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb b (TLe.refl _)⟩

theorem push_test {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    {P : M.obj → Prop} (hd : D (base M) P) :
    Cone (fun x => P (f x)) ↔ AE (fun r => P (degree r)) := by
  obtain ⟨D,_,hdg,_⟩ := quotient M
  obtain ⟨Y,hY⟩ := sep D hd
  have e (x) : M.mem (f x) Y ↔ P (f x) :=
    (hY _).trans (and_iff_right ((hdg _).mpr (ht x)))
  have k (r : Real M) : M.mem (degree r) Y ↔ P (degree r) :=
    (hY _).trans (and_iff_right ((hdg _).mpr ⟨_,rfl⟩))
  have t := hp Y
  simp only [e,k] at t
  exact t

theorem cone_avoids {f : Real M → M.obj} (ht : DegreeValued f) (hp : Push f)
    (r : Real M) : Cone (fun x => f x ≠ degree r) :=
  (push_test ht hp (P:=fun d => d ≠ degree r) (by fo)).mpr (singleton_null r)

/-- The relation is a set of ordered pairs of actual degrees. -/
def test (M : Model.{u}) (R d : M.obj) (y : Real M) :=
  M.atPair R d (degree y)

def EventuallyAt (M : Model.{u}) (R d : M.obj) :=
  Cone (fun y => test M R d y)

def AllAbove (M : Model.{u}) (R : M.obj) (c r : Real M) :=
  ∀ y, TLe (join c r) y → test M R (degree r) y

def EvalAt (M : Model.{u}) (R : M.obj) (c r : Real M) :=
  ∀ y, TLe (join c r) y → (test M R (degree r) y ↔ EventuallyAt M R (degree r))

def Stable (M : Model.{u}) (R : M.obj) := ∃ c, AE (EvalAt M R c)

syntax "f863" : tactic
macro_rules
  | `(tactic| f863) => `(tactic| repeat' first
    | with_reducible apply D.allR | with_reducible apply RV.join
    | with_reducible apply V.degree | fo5)

theorem eventual_def (M : Model.{u}) (R : M.obj) :
    D (base M) (EventuallyAt M R) := by
  unfold EventuallyAt Cone test Sets.atPair; f863

def AllReps (M : Model.{u}) (R : M.obj) (c : Real M) (d : M.obj) :=
  ∀ r : Real M, degree r = d → AllAbove M R c r

theorem all_def (M : Model.{u}) (R : M.obj) (c : Real M) :
    D (base M) (AllReps M R c) := by
  unfold AllReps AllAbove test Sets.atPair; f863

theorem all_iff (M : Model.{u}) (R : M.obj) (c r : Real M) :
    AllReps M R c (degree r) ↔ AllAbove M R c r := by
  refine ⟨fun h => h _ rfl,fun h s e y hy => ?_⟩
  rw [e]
  exact h y (join_le ((join_l _ _).trans hy)
    (((degree_eq _ _).mp e).2.trans ((join_r _ _).trans hy)))

def EvalReps (M : Model.{u}) (R : M.obj) (c : Real M) (d : M.obj) :=
  ∀ r : Real M, degree r = d → EvalAt M R c r

theorem eval_def (M : Model.{u}) (R : M.obj) (c : Real M) :
    D (base M) (EvalReps M R c) := by
  unfold EvalReps EvalAt EventuallyAt Cone test Sets.atPair; f863

theorem eval_iff (M : Model.{u}) (R : M.obj) (c r : Real M) :
    EvalReps M R c (degree r) ↔ EvalAt M R c r := by
  refine ⟨fun h => h _ rfl,fun h s e y hy => ?_⟩
  rw [e]
  exact h y (join_le ((join_l _ _).trans hy)
    (((degree_eq _ _).mp e).2.trans ((join_r _ _).trans hy)))

end
end IU863
