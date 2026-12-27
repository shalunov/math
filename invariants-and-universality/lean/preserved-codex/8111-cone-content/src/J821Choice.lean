import J821Runs
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def DefRel (M : Model.{u}) (P : N M → Fn M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {t : Γ → Fn M},
    Num A i → FnV A t → D A (fun a => P (i a) (t a))

def row (M : Model.{u}) (G : M.obj) (i : N M) := val M (read M G i.v)
theorem rowD (g : V A f) (a : Num A i) : FnV A (fun x => row M (f x) (i x)) :=
  FnV.rd (g.rd a.v)

theorem inside_const (n : N M) : Inside (fun _ => n) := graph_exists (Num.const n)

theorem choice_sequence (ad : AD M) {P : N M → Fn M → Prop} (d : DefRel M P)
    (h : ∀ i, ∃ t, Inside t ∧ P i t) :
    ∃ G : M.obj, ∀ i, P i (row M G i) := by
  let W := fun p q : Fn M => ¬P (p 0) q
  have a : PayDef M W := by
    intro Γ A f g u v
    exact (d (Num.val u (Num.const 0)) (FnV.rd v)).neg
  rcases determine ad a with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · obtain ⟨t,e,r⟩ := h (s (cp 0 0))
    have z := w _ _ (runI_in hs e) e (playsI hs e)
    have u : runI s t 0 = s (cp 0 0) := by
      rw [playsI hs e 0,hist_zero (runI_in hs e) e]
    unfold W at z
    rw [u] at z
    exact (z r).elim
  · let q := fun n : N M => runII s (fun _ => n)
    have u : FnV (base M) (fun a => q (asN M a)) :=
      runIID hs (t:=fun a _ => asN M a) (Num.norm (V.root M)).up
    obtain ⟨G,r⟩ := seq_exists M (f:=fun i => graphOf (q i)) u.graph
    refine ⟨G,fun i => ?_⟩
    have e : Inside (q i) := runII_in hs (inside_const i)
    rw [row,r,e.graph.fun_eq]
    exact not_not.mp (w _ _ (inside_const i) e (playsII hs (inside_const i)))

def ChoiceDef (M : Model.{u}) (P : N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → D A (fun a => P (i a) (x a))
def entry (M : Model.{u}) (G : M.obj) (i : N M) := tape (row M G i)
theorem entryD (g : V A f) (a : Num A i) : RV A (fun x => entry M (f x) (i x)) :=
  (rowD g a).tape

theorem real_choice (ad : AD M) {P : N M → Real M → Prop} (d : ChoiceDef M P)
    (h : ∀ i, ∃ b, P i b) : ∃ G : M.obj, ∀ i, P i (entry M G i) := by
  let Q := fun i t => P i (tape t)
  have c : DefRel M Q := by
    intro Γ A i t a b
    exact d a b.tape
  apply choice_sequence ad c
  intro i
  obtain ⟨b,e⟩ := h i
  refine ⟨bit b,bitIn b,?_⟩
  have u : tape (bit b) = b :=
    Real.by_bit fun n => ((bitIn b).bit_tape _).trans (bit_bool _ _)
  rwa [show Q i (bit b) = P i (tape (bit b)) from rfl,u]

end IU821FO

