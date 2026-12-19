module
public import Witness8
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n m : ℕ} {I : Type} {α : Type} {U : Set (α → ℂ)}

def readBase (n : ℕ) (z : Space (width n)) : Space n :=
  fun j => ((decode n z).1 j).re

theorem readBase_cont (n : ℕ) : ContinuousOn (readBase n) {v | cube v} :=
  continuousOn_pi.mpr fun i => Complex.continuous_re.comp_continuousOn
    (continuousOn_pi.mp (decode_cont n).fst i)

theorem readBase_onto (x : Space n) : ∃ v, cube v ∧ readBase n v = x := by
  obtain ⟨v,hv,he⟩ := decode_onto ((fun i => (x i:ℂ)),(0 : Vec n))
  exact ⟨v,hv,by unfold readBase; rw [he]; rfl⟩

theorem cube_preconnected (m : ℕ) : IsPreconnected {x : Space m | cube x} := by
  suffices Convex ℝ {x : Space m | cube x} from this.isPreconnected
  intro x hx y hy a b ha hb he
  have h : a • x + b • y = mix x y b := by
    funext i
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a = 1 - b by linarith]
    ring
  rw [h]
  exact segment hx hy ⟨hb,by linarith⟩

def Pf (F : (I → ℝ) → Set (Space n)) :=
  Form true (joint (parameters I) (vars n)) (fun z => z.2 ∈ F z.1)

theorem applyPf {F : (I → ℝ) → Set (Space n)} (h : Pf F)
    {s : α → I → ℝ} {x : α → Space n}
    (hs : ∀ i, Term U (fun a => s a i)) (hx : Tuple U x) :
    Pred U (fun a => x a ∈ F (s a)) := by
  apply Form.subst_input h id (fun a => (s a,x a))
  rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · exact hs i
  exact hx j

theorem fiber_def {F : (I → ℝ) → Set (Space n)} (h : Pf F) (s : I → ℝ) :
    Def (F s) := applyPf h (s := fun _ => s) (fun _ => lit _) (identity n)

def componentDomain (F : Space m → Set (Space n)) := {z : Space (m + width n) |
  cube (front m (width n) z) ∧ readBase n (front m (width n) z) ∈ F (back m (width n) z)}

theorem domain_def {F : Space m → Set (Space n)} (h : Pf F) : Def (componentDomain F) := by
  have hx := identity (m+width n)
  have hb := back_tuple (n := m) (k := width n) hx
  have hv := front_tuple (n := m) (k := width n) hx
  have hd : Tuple (vars (m+width n)) (fun z => readBase n (front m (width n) z)) :=
    fun j => (decoded_expr hv (.inl j)).re
  exact (cube_term hv).conj (applyPf h hb hd)

def ConnectedCover (X : Set (Space n)) (l : ℕ) :=
  ∃ Z : Fin l → Set (Space n), (∀ i, Z i ⊆ X ∧ IsPreconnected (Z i)) ∧
    ∀ x ∈ X, ∃ i, x ∈ Z i

theorem component_bound (u : Unary) {F : Space m → Set (Space n)} (h : Pf F) :
    ∃ l, ∀ r, ConnectedCover (F r) l := by
  classical
  obtain ⟨ι,I,C,hc⟩ := tower (n := m) (k := width n) u (domain_def h) fun _ h => h.1
  refine ⟨Fintype.card ι,fun r => ?_⟩
  let V := fun i => {v : Space (C i).q | cube v ∧ r ∈ (C i).S}
  let G := fun i (v : Space (C i).q) => readBase n (front m (width n) ((C i).f r v))
  have hm (i) (v : Space (C i).q) (hv : v ∈ V i) :
      cube (front m (width n) ((C i).f r v)) ∧ G i v ∈ F r := by
    obtain ⟨hy,hr⟩ := (hc r _).mpr ⟨i,hv.2,v,hv.1,rfl⟩
    have he := hy.2
    rw [hr] at he
    exact ⟨hy.1,he⟩
  let e := Fintype.equivFin ι
  refine ⟨fun j => G (e.symm j) '' V (e.symm j),?_,?_⟩
  · suffices ∀ i, G i '' V i ⊆ F r ∧ IsPreconnected (G i '' V i) from fun _ => this _
    intro i
    refine ⟨image_subset_iff.mpr (fun v hv => (hm i v hv).2),?_⟩
    by_cases hr : r ∈ (C i).S
    · have hv : V i = {v | cube v} := by ext; simp [V,hr]
      apply IsPreconnected.image (hv.symm ▸ cube_preconnected (C i).q)
      apply (readBase_cont n).comp ((front_cont m (width n)).comp_continuousOn
        (((C i).vertical r hr).mono fun _ h => h.1))
      exact fun v h => (hm i v h).1
    simp [V,hr,isPreconnected_empty]
  intro x hx
  obtain ⟨v,hv,hx'⟩ := readBase_onto x
  obtain ⟨y,hr,he⟩ := assemble r v
  have hy : y ∈ componentDomain F := ⟨he.symm ▸ hv,by rw [hr,he,hx']; exact hx⟩
  obtain ⟨i,hi,w,hw,ew⟩ := (hc r _).mp ⟨hy,hr⟩
  have hhit (l : ι) (eq : l = i) : x ∈ G l '' V l := by
    subst l
    exact ⟨w,⟨hw,hi⟩,by unfold G; rw [ew,he,hx']⟩
  exact ⟨e i,hhit _ (e.symm_apply_apply i)⟩

theorem uniform_components (u : Unary) {A : Set (Set (Space n))} (h : Family true A) :
    ∃ l, ∀ X ∈ A, ConnectedCover X l := by
  obtain ⟨I,inst,F,hF,h⟩ := h
  let e := Fintype.equivFin I
  let G := fun z : Space (Fintype.card I) => F (fun i => z (e i))
  have hg : Pf G := by
    let U := joint (parameters (Fin (Fintype.card I))) (vars n)
    apply applyPf (U := U) (F := F) hF (s := fun (z : Space (Fintype.card I) × Space n) => fun i => z.1 (e i)) (x := Prod.snd)
    · exact fun i => .var (Or.inl ⟨_,⟨e i,rfl⟩,rfl⟩)
    exact fun i => .var (Or.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  obtain ⟨l,hl⟩ := component_bound u hg
  refine ⟨l,fun X hx => ?_⟩
  obtain ⟨t,rfl⟩ := h X hx
  have he : G (t ∘ e.symm) = F t := by
    unfold G
    congr 1
    funext i
    exact congrArg t (e.symm_apply_apply i)
  rw [← he]
  exact hl _
end EAC.ResultI.Count.HP.Local
end
