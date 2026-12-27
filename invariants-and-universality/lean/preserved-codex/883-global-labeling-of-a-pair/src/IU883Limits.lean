import IU883Programs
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

/-- Prefix neighborhoods in the space of successful runs of ONE fixed program. -/
def Near (x : Real M) (p : N M) (P : Real M → M.obj → Prop) :=
  ∃ k, ∀ y G, Close x y k → Run y p G → P y G

def Approached (x : Real M) (p : N M) :=
  ∀ k, ∃ y G, Close x y k ∧ Run y p G

def Holds (x : Real M) (p i j t : N M) :=
  Near x p fun _ G => entry M G i j = t
def Fixed (x : Real M) (p : N M) (F : M.obj) (i : N M) :=
  ∀ j, Holds x p i j (entry M F i j)
def Prior (x : Real M) (p : N M) (F : M.obj) (i : N M) :=
  ∀ j, j < i → Fixed x p F j

theorem near_d {P : Γ → Real M → M.obj → Prop} (h : RV A a) (q : Num A i)
    (d : D A.up.up.up (fun t => P t.1.1.1 (view M t.1.2) t.2)) :
    D A (fun t => Near (a t) (i t) (P t)) := by
  apply D.exN
  apply D.allR
  apply D.all
  have y' := RV.view (V.last A.up).up
  exact (Causal.close_d h.up.up.up y' (Num.norm (V.last A)).up.up).imp
    ((run_d y' q.up.up.up (V.last _)).imp d)

theorem holds_d (h : RV A a) (q : Num A i) (o : Num A j) (e : Num A k) (u : Num A l) :
    D A (fun t => Holds (a t) (i t) (j t) (k t) (l t)) :=
  near_d (P:=fun t _ G => entry M G (j t) (k t) = l t) h q
    (((dEntry (V.last _) o.up.up.up).call e.up.up.up).eq u.up.up.up)

theorem fixed_d (x : Real M) (p : N M) (F : M.obj) (u : Num A j) :
    D A (fun t => Fixed x p F (j t)) := by
  apply D.allN
  have r := Num.norm (V.last A)
  exact holds_d (RV.const _) (Num.const _) u.up r ((dEntry (V.const F) u.up).call r)

theorem restrict_close (e : Close x y n) (h : m ≤ n) : Close x y m := fun _ l => e _ (tll l h)
theorem refl_close (x : Real M) (i : N M) : Close x x i := fun _ _ => rfl
theorem switch_close (h : Close x y n) : Close y x n := fun i e => (h i e).symm
theorem trans_close (h : Close x y n) (k : Close y z n) : Close x z n :=
  fun i e => (h i e).trans (k i e)

variable {P Q : Real M → M.obj → Prop}
theorem Near.change (u : Near x p P) (e : ∀ y G, Run y p G → P y G → Q y G) :
    Near x p Q := by
  obtain ⟨i,h⟩ := u
  exact ⟨i,fun y G l r => e y G r (h _ _ l r)⟩
theorem Near.both (u : Near x p P) (v : Near x p Q) :
    Near x p (fun y G => P y G ∧ Q y G) := by
  obtain ⟨i,h⟩ := u
  obtain ⟨j,k⟩ := v
  exact ⟨plus i j,fun y G l r =>
    ⟨h y G (restrict_close l (leP _ _)) r,k y G (restrict_close l (leQ _ _)) r⟩⟩
theorem Near.get (u : Near x p P) (e : Approached x p) : ∃ y G, Run y p G ∧ P y G := by
  obtain ⟨i,h⟩ := u
  obtain ⟨y,G,l,r⟩ := e i
  exact ⟨y,G,r,h _ _ l r⟩

theorem held_all {j : N M} (h : Fixed x p F j) (i b : N M) :
    Near x p (fun _ G => ∀ k, k < b → entry M G j (cp i k) = entry M F j (cp i k)) := by
  apply D.ind (r:=fun b => Near x p (fun _ G =>
    ∀ k, k < b → entry M G j (cp i k) = entry M F j (cp i k))) _ _ _ b
  · apply near_d (P:=fun t _ G => ∀ k, k < asN M t →
      entry M G j (cp i k) = entry M F j (cp i k)) (RV.const _) (Num.const _)
    unfold entry; fd
  · exact ⟨0,fun _ _ _ _ k e => (lt0 k e).elim⟩
  · intro l t
    apply (t.both (h (cp i l))).change
    intro y G _ e k u
    rcases ltS.mp u with rfl|d
    · exact e.2
    · exact e.1 k d

def cycleVal (F : M.obj) (j k i n : N M) :=
  iter (entry M F j (lo i)) (fun a b => entry M F k (cp (lo i) (cp a b))) n

theorem cycle_step (F : M.obj) (k i : N M) :
    Step (fun a b => entry M F k (cp (lo i) (cp a b))) :=
  fun a b => (dEntry (V.const _) (Num.const _)).call ((Num.const _).cp (a.cp b))

theorem held_cycle {j k : N M} (h : Fixed x p F j) (u : Fixed x p F k) (i b : N M) :
    Near x p (fun _ G => cycleVal G j k i b = cycleVal F j k i b) := by
  apply D.ind (r:=fun b => Near x p (fun _ G =>
    cycleVal G j k i b = cycleVal F j k i b)) _ _ _ b
  · apply near_d (P:=fun t _ G => cycleVal G j k i (asN M t) = cycleVal F j k i (asN M t))
      (RV.const _) (Num.const _)
    unfold cycleVal entry; fx
  · apply Near.change (P:=fun _ G => entry M G j (lo i) = entry M F j (lo i)) (h _)
    intro y G _ e
    unfold cycleVal
    rw [iter_zero _ (cycle_step G k i),iter_zero _ (cycle_step F k i),e]
  · intro l g
    apply (g.both (u (cp (lo i) (cp l (cycleVal F j k i l))))).change
    intro y G _ e
    unfold cycleVal at *
    rw [iter_succ _ (cycle_step G k i),iter_succ _ (cycle_step F k i),e.1]
    exact e.2

end IU883.Global
