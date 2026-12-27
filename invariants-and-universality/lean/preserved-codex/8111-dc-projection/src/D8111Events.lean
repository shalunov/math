import D8111Isolated

/-! Effective closure of each internal sigma family for the formulas
used in the derivative and the isolated domains. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def event (P : M.obj → Prop) := Chart.part M (plays M).box P
def Visible (X : M.obj) (P : M.obj → Prop) :=
  D (base M) P ∧ M.mem (event P) X
variable {X : M.obj} {P Q : M.obj → Prop}
theorem sub_event (d : D (base M) P) : M.sub (event P) (plays M).box :=
  fun z t => ((Chart.part_spec (B:=(plays M).box) d z).mp t).1
theorem event_at (d : D (base M) P) (p : Plays M) :
    (plays M).test (event P) p ↔ P (addr p) :=
  (Chart.part_spec d _).trans (and_iff_right ((plays M).bound p))
theorem Visible.has (p : Visible X P) : (plays M).Has X (event P) :=
  ⟨sub_event p.1,p.2⟩

theorem visible_open (σ : (plays M).Sigma X) (d : D (base M) P)
    (o : (plays M).IsOpen (fun p => P (addr p))) : Visible X P := by
  have e : (plays M).test (event P) = (fun p => P (addr p)) :=
    funext fun p => propext (event_at d p)
  exact ⟨d,σ.opens _ (sub_event d) (e.symm ▸ o)⟩
theorem visible_const (σ : (plays M).Sigma X) (T : Prop) :
    Visible X (fun _ => T) := by
  apply visible_open σ _ (fun _ h => ⟨0,fun _ _ => h⟩)
  by_cases t : T
  · exact (D.no _).neg.congr fun _ => iff_of_true (fun a => a) t
  exact (D.no _).congr fun _ => iff_of_false (fun a => a) t

theorem Visible.neg (p : Visible X P) (σ : (plays M).Sigma X) :
    Visible X (fun z => ¬ P z) :=
  ⟨p.1.neg,σ.negate _ p.has _ (sub_event p.1.neg) fun x =>
    (event_at p.1.neg x).trans (not_congr (event_at p.1 x).symm)⟩
theorem Visible.and (p : Visible X P) (σ : (plays M).Sigma X) (q : Visible X Q) :
    Visible X (fun z => P z ∧ Q z) :=
  ⟨p.1.and q.1,σ.inter _ _ p.has q.has _ (sub_event (p.1.and q.1)) fun x =>
    (event_at (p.1.and q.1) x).trans (and_congr (event_at p.1 x).symm (event_at q.1 x).symm)⟩
theorem Visible.congr (p : Visible X P) (e : ∀ z, P z ↔ Q z) : Visible X Q :=
  (show P = Q from funext fun z => propext (e z)) ▸ p
theorem Visible.imp (p : Visible X P) (σ : (plays M).Sigma X) (q : Visible X Q) :
    Visible X (fun z => P z → Q z) :=
  ((p.and σ (q.neg σ)).neg σ).congr fun _ =>
    ⟨fun a b => not_not.mp fun c => a ⟨b,c⟩,fun a b => b.2 (a b.1)⟩

theorem eventD {T : Γ → M.obj → Prop}
    (t : D A.up.up (fun u => T u.1.1 u.2)) : V A (fun z => event (T z)) := by
  apply V.pick (r:=fun z E => ∀ a, M.mem a E ↔ M.mem a (plays M).box ∧ T z a) (V.const _)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff ((z.mem (V.const _)).and t)

theorem visible_ex (σ : (plays M).Sigma X) {R : N M → M.obj → Prop}
    (d : FamilyD R) (h : ∀ i, Visible X (R i)) : Visible X (fun z => ∃ i, R i z) := by
  obtain ⟨G,g⟩ := exact_seq (f:=fun i => event (R i))
    (eventD (T:=fun z => R (asN M z)) (d (Num.norm (V.root M)).up.up (V.last _)))
  have e : D (base M) (fun z => ∃ i, R i z) := by
    apply D.exN
    exact d (Num.norm (V.last _)) (V.root M).up
  refine ⟨e,σ.union G ?_ _ (sub_event e) ?_⟩
  · intro i
    rw [g.2]
    exact (h i).has
  intro p
  refine (event_at e p).trans (exists_congr fun i => ?_)
  rw [g.2]
  exact (event_at (h i).1 p).symm

theorem visible_all (σ : (plays M).Sigma X) {R : N M → M.obj → Prop}
    (d : FamilyD R) (h : ∀ i, Visible X (R i)) : Visible X (fun z => ∀ i, R i z) :=
  ((visible_ex σ (R:=fun i z => ¬ R i z) (fun n v => (d n v).neg)
    (fun i => (h i).neg σ)).neg σ).congr
      fun _ => ⟨fun a i => not_not.mp fun b => a ⟨i,b⟩,fun a ⟨i,b⟩ => b (a i)⟩

end IU8111DC
