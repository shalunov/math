import IU883Normalize
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

/-- Fixed finite Borel operations. The real at a leaf holds all cylinder
lists for all internal indices at once. At a countable union the index
is extended by one arbitrary member of the model's own omega. -/
inductive Form
| basic
| neg (e : Form)
| meet (e f : Form)
| union (e : Form)

def Eval (e : Form) (c : Real M) (n : N M) (x : Real M) : Prop :=
  match e with
  | .basic => ∃ w, M.mem (cp n w).v c.v ∧ Cylinder w x
  | .neg b => ¬ Eval b c n x
  | .meet b d => Eval b (evenPart c) n x ∧ Eval d (oddPart c) n x
  | .union b => ∃ k : N M, Eval b c (cp n k) x

abbrev Event (M : Model.{u}) := N M → Real M → Prop
def Borel (P : Event M) := ∃ (e : Form) (c : Real M), ∀ n x, P n x ↔ Eval e c n x
def Definable (P : Event M) := ∀ {Δ : Type u} {B : Ctx M Δ} {j : Δ → N M} {z : Δ → Real M},
  Num B j → RV B z → D B (fun t => P (j t) (z t))

variable {P Q : Event M}
theorem Borel.congr (h : Borel P) (k : ∀ i x, P i x ↔ Q i x) : Borel Q := by
  obtain ⟨e,c,u⟩ := h
  exact ⟨e,c,fun i x => (k i x).symm.trans (u i x)⟩

theorem Borel.neg (h : Borel P) : Borel (fun i x => ¬ P i x) := by
  obtain ⟨e,c,u⟩ := h
  exact ⟨.neg e,c,fun i x => by simp only [Eval,u]⟩

theorem Borel.and (h : Borel P) (g : Borel Q) : Borel (fun i x => P i x ∧ Q i x) := by
  obtain ⟨e,c,u⟩ := h
  obtain ⟨d,b,v⟩ := g
  exact ⟨.meet e d,join c b,fun i x => by
    simp only [Eval,(Causal.parts _ _).1,(Causal.parts _ _).2,u,v]⟩

theorem Borel.or (h : Borel P) (g : Borel Q) : Borel (fun i x => P i x ∨ Q i x) := by
  apply (h.neg.and g.neg).neg.congr
  intro i x
  by_cases e : P i x <;> simp [e]

theorem Borel.any (h : Borel P) : Borel (fun i x => ∃ k, P (cp i k) x) := by
  obtain ⟨e,c,u⟩ := h
  exact ⟨.union e,c,fun i x => by rw [Eval]; exact exists_congr fun k => u _ _⟩

theorem Borel.all (h : Borel P) : Borel (fun i x => ∀ k, P (cp i k) x) := by
  apply h.neg.any.neg.congr
  intro i x; exact not_exists_not

theorem Borel.basic (d : Definable P)
    (o : ∀ i x, P i x → ∃ n, ∀ y, Close x y n → P i y) : Borel P := by
  let R := fun t => ∀ y : Real M, Cylinder (hi (asN M t)) y → P (lo (asN M t)) y
  have p : D (base M) R := by
    apply D.allR
    have z := RV.view (V.last (base M))
    have k' := (Num.norm (V.root M)).up
    exact (dCylinder k'.hi z).imp (d k'.lo z)
  obtain ⟨B,h⟩ := sep M.omega p
  let c : Real M := ⟨B,fun _ u => ((h _).mp u).1⟩
  have e (i w : N M) : M.mem (cp i w).v c.v ↔ ∀ y, Cylinder w y → P i y := by
    change M.mem _ B ↔ _
    rw [h,and_iff_right (cp i w).ok]; unfold R; rw [asN_v,lo_cp,hi_cp]
  refine ⟨.basic,c,fun i x => ?_⟩
  rw [Eval]
  constructor
  · intro a
    obtain ⟨n,u⟩ := o i x a
    exact ⟨headWord x n,(e _ _).mpr (fun y t => u y (Causal.close_self t)),cylinder_self _ _⟩
  · rintro ⟨w,b,l⟩; exact (e _ _).mp b x l

theorem eval_def (e : Form) (c : Real M) : Definable (Eval e c) := by
  induction e generalizing c with
  | basic =>
    intro Δ B j z i' x'
    rw [show Eval .basic c = fun n x => ∃ w, M.mem (cp n w).v c.v ∧ Cylinder w x from rfl]
    apply D.exN
    have k' := Num.norm (V.last B)
    exact ((i'.up.cp k').v.mem (V.const _)).and (dCylinder k' x'.up)
  | neg b h =>
    intro Δ B j z i' x'
    exact (h c i' x').neg
  | meet b d h k =>
    intro Δ B j z i' x'
    exact (h (evenPart c) i' x').and (k (oddPart c) i' x')
  | union b h =>
    intro Δ B j z i' x'
    apply D.exN (r:=fun t k => Eval b c (cp (j t) k) (z t))
    exact h c (i'.up.cp (Num.norm (V.last _))) x'.up

theorem Borel.definable (h : Borel P) : Definable P := by
  obtain ⟨e,c,t⟩ := h
  intro Δ B j z i' x'
  exact (eval_def e c i' x').congr fun _ => (t _ _).symm

/-- Reindex the uniform cylinder families by an internal numerical graph.
No choice of a sequence of Borel codes is involved. -/
theorem eval_pull (e : Form) (c : Real M) {f : Fn M} (d : Inside f) :
    Borel (fun n x => Eval e c (f n) x) := by
  induction e generalizing c f with
  | basic =>
    refine Borel.basic (fun h k => eval_def .basic c ((FnV.fixed d).call h) k) ?_
    intro i x t
    obtain ⟨w,l,r⟩ := t
    exact ⟨lo w,fun _ u => ⟨w,l,Causal.cyl_transfer r u⟩⟩
  | neg b h => exact (h c d).neg
  | meet b u h g => exact (h (evenPart c) d).and (g (oddPart c) d)
  | union b h =>
    let t := fun i => cp (f (lo i)) (hi i)
    have r : Inside t := by
      have j' := Num.norm (V.root M)
      exact graph_exists (((FnV.fixed d).call j'.lo).cp j'.hi)
    apply (h c r).any.congr
    intro i x
    simp only [t,lo_cp,hi_cp,Eval]

theorem Borel.pull (h : Borel P) (f : Fn M) (d : Num (base M) (fun t => f (asN M t))) :
    Borel (fun n x => P (f n) x) := by
  obtain ⟨e,c,t⟩ := h
  exact (eval_pull e c (graph_exists (t:=f) d)).congr fun _ _ => (t _ _).symm

end IU883.Global
