import K852Fair
import K852All
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

variable {P Q : Real M → Prop} {F : N M → Real M → Prop} {G : M.obj} {C : Real M}

def BSet (P : Real M → Prop) := IU851.Borel M (event P)
theorem empty_event {P : Real M → Prop} (d : Region M P) (h : ∀ a, ¬P a) : BSet P := by
  have e : event P = M.empty := M.ext _ _ fun z =>
    iff_of_false (fun t => h _ ((mem_event d z).mp t).2) (M.empty_spec _)
  unfold BSet; rw [e]; exact IU851.borel_empty M

theorem restrict_const (_d : Region M P) (h : BSet P) (p : Prop) :
    BSet (fun a => p ∧ P a) := by
  by_cases u : p
  · simp only [u,true_and]; exact h
  simp only [u,false_and]
  exact empty_event (P:=fun _ : Real M => False)
    (fun _ => ((V.const M.empty).mem (V.const M.empty)).congr
      (fun _ => iff_of_false (M.empty_spec _) id)) (fun _ => id)

theorem measurable_inter (d : Region M P) (e : Region M Q) (p : BSet P) (q : BSet Q) :
    BSet (fun a => P a ∧ Q a) := by
  have h : event (fun a => P a ∧ Q a) = IU851.meet M (event P) (event Q) := by
    apply M.ext; intro z
    rw [IU851.mem_meet,mem_event d,mem_event e,
      mem_event (P:=fun a => P a ∧ Q a) (fun v => (d v).and (e v))]
    exact ⟨fun t => ⟨⟨t.1,t.2.1⟩,t.1,t.2.2⟩,fun t => ⟨t.1.1,t.1.2,t.2.2⟩⟩
  unfold BSet; rw [h]; exact IU851.borel_meet p q

theorem measurable_allN (d : ChoiceDef M F) (b : ∀ i, BSet (F i)) :
    BSet (fun a => ∀ i, F i a) := by
  let T := fun i a => ¬ F i a
  have t : ChoiceDef M T := fun i x => (d i x).neg
  have u : Region M (fun a => ∃ i, T i a) := region_ex t
  have m := measurable_neg u (measurable_union t
    (fun i => measurable_neg (fun v => d (Num.const _) v) (b i)) u (fun _ => Iff.rfl))
  have r : (fun a => ¬∃ i, T i a) = (fun a => ∀ i, F i a) := by
    funext a; apply propext; simp only [T,not_exists,not_not]
  rwa [r] at m

theorem measurable_bits (c : Borel G C) (i : N M) :
    BSet (fun a => bit (chosen M G a) i = 1) := by
  let T := fun j k => OpenAt C (cp i (cp j k))
  let U := fun j a => ∀ k, T j k a
  have d : ChoiceDef M U := by
    intro Γ A j x t r
    apply D.allN
    exact openD (RV.const _) ((Num.const _).cp (t.up.cp (Num.norm (V.last _)))) r.up
  have u : Region M (fun a => bit (chosen M G a) i = 1) := fun x =>
    (bitD (RV.view ((V.const _).rd x.v)) (Num.const _)).eq (Num.const _)
  apply measurable_union d _ u (fun a => (read_rel c.1).mp (chosen_rel c a) i)
  exact fun j => measurable_allN (F:=T j) (fun n a =>
    openD (RV.const _) ((Num.const _).cp ((Num.const _).cp n)) a) (fun _ => open_measurable _ _)

def Marked (M : Model.{u}) (G : M.obj) (n i : N M) (a : Real M) := Mark (chosen M G a) n i
theorem markedD (G : M.obj) (n : N M) : ChoiceDef M (Marked M G n) :=
  fun i v => markD (RV.view ((V.const G).rd v.v)) (Num.const _) i
theorem measurable_mark (c : Borel G C) (n i : N M) : BSet (Marked M G n i) := by
  have e : Marked M G n i = (fun a => bit (chosen M G a) (cp n i) = 1) :=
    funext fun _ => propext bit_one.symm
  rw [e]; exact measurable_bits c _

def Above (M : Model.{u}) (G : M.obj) (n m : N M) (a : Real M) := m < coordinate M G a n
theorem aboveD (G : M.obj) (u : Num A i) (v : Num A j) (t : RV A x) :
    D A (fun r => Above M G (i r) (j r) (x r)) := v.lt ((coordinateD M G t).call u)

theorem measurable_above (c : Borel G C) (n m : N M) :
    BSet (Above M G n m) := by
  let T := fun i a => Marked M G n i a ∧
    ¬ ∃ j, j ≠ i ∧ Marked M G n j a
  let F := fun i a => m < i ∧ T i a
  have t : ChoiceDef M T := by
    intro Γ A i x u v
    apply D.and (markedD G n u v); apply D.neg; apply D.exN
    let j := Num.norm (V.last A)
    exact (j.eq u.up).neg.and (markedD G n j v.up)
  have f : ChoiceDef M F := fun i a => ((Num.const _).lt i).and (t i a)
  have each (i) : BSet (F i) := by
    let H := fun j a => j ≠ i ∧ Marked M G n j a
    have r : ChoiceDef M H := fun j a =>
      (j.eq (Num.const i)).neg.and (markedD G n j a)
    have b := measurable_union r (fun j =>
      restrict_const (fun v => markedD G n (Num.const j) v) (measurable_mark c n j) _)
      (region_ex r) (fun _ => Iff.rfl)
    exact restrict_const (P:=T i) (fun v => t (Num.const _) v)
      (measurable_inter (fun v => markedD G n (Num.const _) v)
        (fun v => (region_ex r v).neg) (measurable_mark c n i)
        (measurable_neg (region_ex r) b)) _
  apply measurable_union f each (fun v => aboveD G (Num.const _) (Num.const _) v)
  intro a
  constructor
  · intro l
    let i := coordinate M G a n
    rcases (pick_iff 0 (Mark (chosen M G a) n) i).mp rfl with ⟨p,u⟩|⟨e,_⟩
    · exact ⟨i,l,p,fun ⟨j,b,k⟩ => b (u j k)⟩
    exact (lt0 m (e ▸ (show m < i from l))).elim
  · rintro ⟨i,l,h,u⟩
    have e : coordinate M G a n = i :=
      pick_spec (p:=Mark (chosen M G a) n) h (fun j p => not_not.mp (fun z => u ⟨j,z,p⟩))
    unfold Above; rwa [e]

end IU852FO
