import RevealReadback
/-! Internal Borel subsets of Cantor space via all internal sigma
algebras containing the bit cylinders. The countable-union clause ranges
over sequence objects of M. Replacement supplies the actual sequences. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

def Test (M : Model.{u}) (p : Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x}, RV A x → D A fun t => p (x t)
def Tests (M : Model.{u}) (p : N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i x}, Num A i → RV A x → D A fun t => p (i t) (x t)
def cell (p : Real M → Prop) :=
  pick M.empty fun s => ∀ z, M.mem z s ↔ M.mem z (M.power M.omega) ∧ p (view M z)

variable {p q : Real M → Prop} {F : N M → Real M → Prop}

theorem cell_spec (h : Test M p) (z : M.obj) :
    M.mem z (cell p) ↔ M.mem z (M.power M.omega) ∧ p (view M z) := by
  obtain ⟨s,v⟩ := sep (M.power M.omega) (h (RV.view (V.root M)))
  have e : cell p = s := pick_spec v (fun u t => M.ext _ _ fun x => (t x).trans (v x).symm)
  rw [e,v]

theorem cell_mem (h : Test M p) (x : Real M) : M.mem x.v (cell p) ↔ p x := by
  rw [cell_spec h,view_eq,and_iff_right ((M.power_spec _ _).mpr x.sub)]
theorem cell_sub (h : Test M p) : M.sub (cell p) (M.power M.omega) :=
  fun _ t => ((cell_spec h _).mp t).1
theorem cellV {Q : Γ → Real M → Prop}
    (h : D A.up.up (fun t => Q t.1.1 (view M t.2))) : V A (fun t => cell (Q t)) := by
  apply V.pick (r:=fun t s => ∀ z, M.mem z s ↔ M.mem z (M.power M.omega) ∧ Q t (view M z))
    (V.const _)
  apply D.all
  let u := V.last A.up
  exact (u.mem (V.last A).up).iff ((u.mem (V.const _)).and h)

theorem cell_seq (h : Tests M F) : ∃ f, ∀ i : N M, read M f i.v = cell (F i) := by
  apply seq_exists
  apply cellV (Q:=fun a => F (asN M a))
  exact h (Num.norm (V.root M)).up.up (RV.view (V.last (base M).up))

def SigmaBits (M : Model.{u}) (s : M.obj) :=
  M.sub s (M.power (M.power M.omega)) ∧
  M.mem (cell (M:=M) (fun _ => True)) s ∧
  (∀ i, M.mem (cell (M:=M) (fun x => bit x i = 1)) s) ∧
  (∀ a, M.mem a s → M.mem (cell (M:=M) (fun x => ¬M.mem x.v a)) s) ∧
  (∀ a b, M.mem a s → M.mem b s →
    M.mem (cell (M:=M) (fun x => M.mem x.v a ∧ M.mem x.v b)) s) ∧
  ∀ f, (∀ i : N M, M.mem (read M f i.v) s) →
    M.mem (cell (M:=M) (fun x => ∃ i : N M, M.mem x.v (read M f i.v))) s

def RealBorel (M : Model.{u}) (a : M.obj) :=
  M.sub a (M.power M.omega) ∧ ∀ s, SigmaBits M s → M.mem a s
def Event (M : Model.{u}) (p : Real M → Prop) := Test M p ∧ RealBorel M (cell p)

theorem make_event (t : Test M p) (v : ∀ s, SigmaBits M s → M.mem (cell p) s) :
    Event M p := ⟨t,cell_sub t,v⟩
theorem Event.congr (a : Event M p) (e : ∀ x, p x ↔ q x) : Event M q :=
  (show p = q from funext fun x => propext (e x)) ▸ a

theorem all_event (M : Model.{u}) : Event M (fun _ => True) := by
  apply make_event _ (fun _ v => v.2.1)
  exact fun _ => (D.no _).neg.congr (fun _ => iff_of_true (fun e => e) trivial)

theorem Event.neg (h : Event M p) : Event M (fun x => ¬p x) := by
  apply make_event (fun v => (h.1 v).neg)
  intro s t
  have e := t.2.2.2.1 _ (h.2.2 _ t)
  simpa only [cell_mem h.1] using e

theorem Event.and (h : Event M p) (v : Event M q) : Event M (fun x => p x ∧ q x) := by
  apply make_event (fun x => (h.1 x).and (v.1 x))
  intro s t
  have e := t.2.2.2.2.1 _ _ (h.2.2 _ t) (v.2.2 _ t)
  simpa only [cell_mem h.1,cell_mem v.1] using e

theorem event_const (M : Model.{u}) (p : Prop) : Event M (fun _ => p) := by
  by_cases h : p
  · exact (all_event M).congr (fun _ => iff_of_true trivial h)
  exact (all_event M).neg.congr (fun _ => iff_of_false (fun v => v trivial) h)

theorem union_event (h : Tests M F) (u : ∀ i, Event M (F i)) :
    Event M (fun x => ∃ i, F i x) := by
  apply make_event
  · intro Δ A x v
    apply D.exN
    exact h (Num.norm (V.last A)) v.up
  intro s t
  obtain ⟨f,w⟩ := cell_seq h
  have z := t.2.2.2.2.2 f (fun i => by rw [w];exact (u i).2.2 s t)
  have q (i : N M) (x : Real M) : M.mem x.v (read M f i.v) ↔ F i x := by
    rw [w,cell_mem (u i).1]
  simpa only [q] using z

theorem inter_event (h : Tests M F) (u : ∀ i, Event M (F i)) :
    Event M (fun x => ∀ i, F i x) := by
  have a := union_event (F:=fun i x => ¬F i x) (fun i v => (h i v).neg) (fun i => (u i).neg)
  exact a.neg.congr fun _ => by simp

theorem coord_event (i : N M) : Event M (fun x => bit x i = 1) :=
  make_event (fun v => (bitD v (Num.const i)).eq (Num.const 1)) fun _ t => t.2.2.1 i

theorem bit_event (i v : N M) : Event M (fun x => bit x i = v) := by
  by_cases h : v = 1
  · subst v; exact coord_event i
  by_cases q : v = 0
  · subst v
    apply (coord_event i).neg.congr
    intro x
    unfold bit;split <;> simp [nz,Ne.symm nz]
  apply (event_const M False).congr
  intro x
  apply iff_of_false id
  intro t
  unfold bit at t
  split at t
  · exact h t.symm
  exact q t.symm
end IURevealed
