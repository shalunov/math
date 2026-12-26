import Satisfy1645
import Sequence1645

/-! Reading finite atomic diagrams on sections. The second coordinate
supplies representatives of every Boolean condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Set Cardinal IU1631 IU1632 History
open scoped Classical
universe u
variable {B D X I R : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

namespace Eval
variable (e : Eval B D)

theorem reflects {p : B} {s : Set D} (h1 : p ≤ e.run s) (h2 : pᶜ ≤ e.run sᶜ) :
    e.run s = p := le_antisymm (compl_le_compl_iff_le.mp (h2.trans_eq (e.neg s).symm)) h1

theorem sections : ∃ v : Eval B (D × Ultra B),
    (∀ s : Set D, v.run {w | w.1 ∈ s} = e.run s) ∧
    ∀ b : B, v.run {w | w.2.holds b} = b := by
  let f (j : Set D × B) := e.run j.1 ⊓ j.2
  let g (j : Set D × B) := {w : D × Ultra B | w.1 ∈ j.1 ∧ w.2.holds j.2}
  have ok (U : Ultra B) (s : Finset (Set D × B)) (h : ∀ j ∈ s, U.holds (f j)) :
      ∃ d, ∀ j ∈ s, d ∈ g j := by
    have hv := holds_fin e U s Prod.fst (fun j hj => U.up inf_le_left (h j hj))
    obtain ⟨d,hd⟩ : ∃ d, ∀ j ∈ s, d ∈ j.1 := by
      by_contra hn
      apply (U.neg _).mp _ hv
      rw [e.neg]
      exact U.up (e.total.ge.trans (e.mono fun d _ hd => hn ⟨d,hd⟩)) U.top
    exact ⟨(d,U),fun j hj => ⟨hd j hj,U.up inf_le_right (h j hj)⟩⟩
  obtain ⟨v,hv⟩ := extend f g ok
  have h1 (s : Set D) : e.run s ≤ v.run {w | w.1 ∈ s} :=
    (le_inf le_rfl le_top).trans ((hv (s,⊤)).trans (v.mono fun _ hw => hw.1))
  have h2 (b : B) : b ≤ v.run {w | w.2.holds b} :=
    (le_inf (le_top.trans e.total.ge) le_rfl).trans ((hv (univ,b)).trans (v.mono fun _ hw => hw.2))
  exact ⟨v,fun s => v.reflects (h1 s) ((e.neg s).le.trans (h1 sᶜ)),
    fun b => v.reflects (h2 b) ((h2 bᶜ).trans (v.mono fun w hw => (w.2.neg b).mp hw))⟩

def eqv (x y : D → X) := e.run {d | x d = y d}

theorem all {p : B} {s : Set D} (h : ∀ d, d ∈ s) : p ≤ e.run s :=
  le_top.trans (e.total.ge.trans (e.mono (fun d _ => h d)))

theorem refl (x : D → X) {p : B} : p ≤ e.eqv x x := e.all (fun _ => rfl)

theorem rev {x y : D → X} {p : B} (h : p ≤ e.eqv x y) : p ≤ e.eqv y x :=
  h.trans (e.mono fun _ hh => Eq.symm hh)

theorem trans {x y z : D → X} {p : B} (h : p ≤ e.eqv x y) (g : p ≤ e.eqv y z) :
    p ≤ e.eqv x z :=
  (le_inf h g).trans ((e.meet _ _).trans (e.mono fun _ hh => Eq.trans hh.1 hh.2))

theorem fin [Finite I] (p : B) (s : I → Set D) (h : ∀ i, p ≤ e.run (s i)) :
    p ≤ e.run {d | ∀ i, d ∈ s i} := by
  have aux (t : Finset I) : p ≤ e.run {d | ∀ i ∈ t, d ∈ s i} := by
    induction t using Finset.induction_on with
    | empty => exact e.all (by simp)
    | @insert i t _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (le_inf (h i) ih).trans (e.meet _ _)
  let _ := Fintype.ofFinite I
  simpa only [Finset.mem_univ,forall_const] using aux Finset.univ

theorem cong [Finite I] {p : B} {x y : I → D → X} (f : (I → X) → X)
    (h : ∀ i, p ≤ e.eqv (x i) (y i)) :
    p ≤ e.eqv (fun d => f (fun i => x i d)) (fun d => f (fun i => y i d)) :=
  (e.fin p (fun i => {d | x i d = y i d}) h).trans
    (e.mono (fun _ hh => congrArg f (funext hh)))

theorem join (s t : Set D) : e.run (s ∪ t) ≤ e.run s ⊔ e.run t := by
  apply compl_le_compl_iff_le.mp
  rw [compl_sup,e.neg,e.neg,e.neg,compl_union]
  exact e.meet _ _

end Eval

namespace History
variable {A : R → (I → X) → Prop} {e : Eval B D} (h : HistoryMap A e a κ)
    {v : Eval B (Label a κ → X)}
    (hv : ∀ r : Demand A D a, e.run (Demand.event r) ≤ v.run {w | Demand.result h r w})

include hv in
theorem atom_eq [Finite I] (x : Row D a X) (r : R) (i : I → Color a) :
    v.run {w | A r (fun j => w (h.tag x (i j)))} =
      e.run {d | A r (fun j => x d (i j))} := by
  let _ := Fintype.ofFinite I
  let s := Finset.univ.image i
  let k (j : I) : ↥s := ⟨i j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hf := Language.atom (a := A) r k
  refine v.reflects (hv ⟨x,s,_,hf⟩) ?_
  rw [e.neg]
  exact hv ⟨x,s,_,Language.neg hf⟩

end History
end IU1645
end
#print axioms IU1645.Eval.sections
#print axioms IU1645.History.atom_eq
