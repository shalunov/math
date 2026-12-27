import D8111Bound

/-! Countable-stage Cantor–Bendixson recursion. The input at state
a is the intersection of the original tree with all the derivatives
at its immediate successors. Its output retains precisely the nodes
with two incomparable extensions in this intersection. -/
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

variable {r : Real M} {z : M.obj}
def input (r : Real M) (z : M.obj) (P : N M → N M → Prop) (q w : N M) :=
  Feasible r z w ∧ ∀ t, Next r q t → P t w
def deriv (T : N M → Prop) (w : N M) :=
  T w ∧ ∃ u v, Split w u v ∧ T u ∧ T v
def algebra (r : Real M) (z : M.obj) (X : Real M) :=
  ∀ q w, deriv (input r z (Mark X) q) w → Mark X q w
def survives (r : Real M) (z : M.obj) (q w : N M) :=
  ∀ X, algebra r z X → Mark X q w
def stageAt (r : Real M) (z : M.obj) := input r z (survives r z)

theorem inputD (u : RV A x) (d : V A a) (n : Num A i) (m : Num A j)
    {P : Γ → N M → N M → Prop}
    (v : D A.up (fun t => P t.1 (asN M t.2) (j t.1))) :
    D A (fun t => input (x t) (a t) (P t) (i t) (j t)) := by
  apply D.and (feasibleD u d m)
  apply D.allN
  exact (nextD u.up n.up (Num.norm (V.last _))).imp v

theorem derivD {T : Γ → N M → Prop} (n : Num A i) (w : D A (fun t => T t (i t)))
    (d : Family A T) : D A (fun t => deriv (T t) (i t)) := by
  apply D.and w; apply D.exN; apply D.exN
  let u := (Num.norm (V.last A)).up
  let v := Num.norm (V.last A.up)
  apply D.and (splitD n.up.up u v)
  have p : D A.up (fun t => T t.1 (asN M t.2)) := d
  apply D.and p.up
  apply D.pull (B:=A.up.up) (r:=fun t => (t.1.1,t.2)) p
  intro f h
  rcases h with rfl|⟨g,hg,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,.inr ⟨g,hg,rfl⟩,rfl⟩

theorem rawD (u : RV A x) (d : V A a) (h : RV A y) (n : Num A i) (m : Num A j) :
    D A (fun t => input (x t) (a t) (Mark (y t)) (i t) (j t)) :=
  inputD u d n m (markD h.up (Num.norm (V.last _)) m.up)
theorem algebraD (u : RV A x) (d : V A a) (h : RV A y) :
    D A (fun t => algebra (x t) (a t) (y t)) := by
  apply D.allN; apply D.allN
  let n := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  apply D.imp _ (markD h.up.up n m)
  apply derivD (T:=fun t : (Γ × M.obj) × M.obj => input (x t.1.1) (a t.1.1) (Mark (y t.1.1)) (asN M t.1.2)) m
  · exact rawD u.up.up d.up.up h.up.up n m
  exact rawD u.up.up.up d.up.up.up h.up.up.up n.up (Num.norm (V.last _))

theorem survivesD (u : RV A x) (d : V A a) (n : Num A i) (m : Num A j) :
    D A (fun t => survives (x t) (a t) (i t) (j t)) := by
  apply IU823FO.D.allR
  let h := RV.view (V.last A)
  exact (algebraD u.up d.up h).imp (markD h n.up m.up)
theorem stageAtD (u : RV A x) (d : V A a) (n : Num A i) (m : Num A j) :
    D A (fun t => stageAt (x t) (a t) (i t) (j t)) :=
  inputD u d n m (survivesD u.up d.up (Num.norm (V.last _)) m.up)
theorem derivedD (u : RV A x) (d : V A a) (n : Num A i) (m : Num A j) :
    D A (fun t => deriv (stageAt (x t) (a t) (i t)) (j t)) :=
  derivD (T:=fun t => stageAt (x t) (a t) (i t)) m (stageAtD u d n m)
    (stageAtD u.up d.up n.up (Num.norm (V.last _)))

theorem deriv_mono {P Q : N M → Prop} {w : N M} (f : ∀ u, P u → Q u) :
    deriv P w → deriv Q w :=
  fun ⟨a,u,v,t,b,c⟩ => ⟨f _ a,u,v,t,f _ b,f _ c⟩
theorem input_mono {P Q : N M → N M → Prop} {w q : N M} (f : ∀ a b, P a b → Q a b) :
    input r z P q w → input r z Q q w :=
  fun ⟨a,e⟩ => ⟨a,fun i d => f _ _ (e i d)⟩
theorem survive_step (q w : N M) :
    deriv (stageAt r z q) w → survives r z q w :=
  fun p X g => g q w (deriv_mono (fun _ => input_mono (fun _ _ t => t X g)) p)
theorem derivative_eq (q w : N M) :
    survives r z q w ↔ deriv (stageAt r z q) w := by
  let n := Num.norm (V.root M)
  obtain ⟨R,h⟩ := mark_set (fun a b => deriv (stageAt r z a) b)
    (derivedD (RV.const r) (V.const z) n.lo n.hi)
  have sub (a b) (t : Mark R a b) : survives r z a b := survive_step _ _ ((h a b).mp t)
  have d : algebra r z R :=
    fun i j t => (h i j).mpr (deriv_mono (fun _ => input_mono sub) t)
  exact ⟨fun t => (h _ _).mp (t R d),survive_step q w⟩

end IU8111DC
