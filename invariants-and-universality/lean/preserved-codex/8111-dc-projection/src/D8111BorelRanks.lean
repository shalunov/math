import D8111Events

/-! Borel measurability at every internal stage, by induction on the
same coded splitting order used for uniform extinction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 330000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {X : M.obj} (σ : (plays M).Sigma X) {r : Real M}
def pairTest (r : Real M) (z : M.obj) (q w u v : N M) :=
  Split w u v ∧ stageAt r z q u ∧ stageAt r z q v
def splits (r : Real M) (z : M.obj) (q w : N M) := ∃ u v, pairTest r z q w u v
theorem pairTestD {l : Γ → N M} (c : RV A x) (d : V A a)
    (m : Num A i) (n : Num A j) (u : Num A k) (v : Num A l) :
    D A (fun t => pairTest (x t) (a t) (i t) (j t) (k t) (l t)) :=
  (splitD n u v).and ((stageAtD c d m u).and (stageAtD c d m v))
theorem splitsD (c : RV A x) (d : V A a) (m : Num A i) (n : Num A j) :
    D A (fun t => splits (x t) (a t) (i t) (j t)) := by
  apply D.exN; apply D.exN
  exact pairTestD c.up.up d.up.up m.up.up n.up.up
    (Num.norm (V.last A)).up (Num.norm (V.last A.up))

include σ
theorem visible_splits (q w : N M) (t : ∀ v, Visible X (fun z => stageAt r z q v)) :
    Visible X (fun z => splits r z q w) := by
  apply visible_ex σ (R:=fun i z => ∃ j, pairTest r z q w i j)
  · intro Γ A i a u d
    apply D.exN
    exact pairTestD (RV.const _) d.up (Num.const _) (Num.const _) u.up (Num.norm (V.last _))
  intro i
  apply visible_ex σ (R:=fun j z => pairTest r z q w i j)
  · exact fun j v => pairTestD (RV.const _) v (Num.const _) (Num.const _) (Num.const _) j
  exact fun j => (visible_const σ (Split w i j)).and σ ((t i).and σ (t j))

theorem visible_input (q : N M)
    (ih : ∀ b, Next r q b → ∀ w, Visible X (fun z => survives r z b w)) (w : N M) :
    Visible X (fun z => stageAt r z q w) := by
  have f : Visible X (fun z => Feasible r z w) :=
    visible_open σ (feasibleD (RV.const _) (V.root _) (Num.const _)) (feasible_open r w)
  apply f.and σ
  apply visible_all σ (R:=fun b z => Next r q b → survives r z b w)
  · exact fun n d => (nextD (RV.const _) (Num.const _) n).imp
      (survivesD (RV.const _) d n (Num.const _))
  intro b
  by_cases e : Next r q b
  · exact (visible_const σ _).imp σ (ih b e w)
  exact (visible_const σ True).congr fun _ => iff_of_true trivial (fun a => (e a).elim)

theorem visible_ranks (h : Thin r) (q : N M) :
    ∀ w, Visible X (fun z => survives r z q w) := by
  have d (i j : N M) := survivesD (RV.const r) (V.root M) (Num.const i) (Num.const j)
  have m (q : N M) : ∀ w, M.mem (event (fun z => survives r z q w)) X := by
    apply (uniform_bound h).induct
      (P:=fun i => ∀ j, M.mem (event (fun z => survives r z i j)) X) _ _ q
    · unfold Internal
      apply D.allN
      let n := (Num.norm (V.root M)).up
      let j := Num.norm (V.last (base M))
      apply V.mem _ (V.const X)
      apply eventD (A:=(base M).up) (T:=fun t z => survives r z (asN M t.1) (asN M t.2))
      exact survivesD (RV.const _) (V.last _) n.up.up j.up.up
    intro a ih w
    have u := visible_input σ (r:=r) a
      (fun b t i => ⟨d b i,ih b t i⟩)
    exact ((u w).and σ (visible_splits σ (r:=r) a w u) |>.congr
      (Q:=fun z => survives r z a w) (fun _ => (derivative_eq (r:=r) a w).symm)).2
  exact fun w => ⟨d q w,m q w⟩

theorem stage_visible (h : Thin r) (q w : N M) : Visible X (fun z => stageAt r z q w) :=
  visible_input σ q (fun i _ => visible_ranks σ h i) w

end IU8111DC
