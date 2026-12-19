module
public import Cylinder
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI
variable {n k : ℕ} {A : Rows k n} {V : Set (Point n)} {R : Point n → Prop}

theorem lift_back (h : Served (imageClosure V A) (Liftable V A)) : Hit V := by
  obtain ⟨v,_,x,hx,hy⟩ := h
  refine ⟨x,hy _ (expo_torus x) ?_⟩
  change addMap A x = v at hx
  exact (congrArg Prod.snd (graph_map A x)).trans (congrArg expo hx)

/-- No extra exclusions are introduced at the terminal problem. -/
theorem serve_from_target (h : Target) (hn : 0 < n) (hv : Hyp V) (hs : Small V)
    (req : Request V R) : Served V R := by
  cases req with
  | root =>
    obtain ⟨x,hx⟩ := h n hn V hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hs
    exact ⟨x,hx,trivial⟩
  | @parent m k U B s l _ =>
    have hm := l.1.1.1.trans l.1.1.2.1
    obtain ⟨x,hx⟩ := h m hm U s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2.2
    have hp := map_into s.1.1 B (p := graph x) hx
    rw [graph_map] at hp
    refine ⟨addMap B x,hp,x,rfl,fun y hy he => ?_⟩
    rw [← torus_product_fiber s l.1]
    refine ⟨hy,graph x,hx,?_⟩
    change Sum.elim x (monMap B (expo x)) = Sum.elim x (monMap B y)
    rw [he]
    exact congrArg (Sum.elim x) (congrArg Prod.snd (graph_map B x))

def Principal (V : Set (Point n)) (R : Point n → Prop) (f : (Coord n → ℂ) → ℂ) :=
  Poly f ∧ (∃ p ∈ V, f (coords p) ≠ 0) ∧ ∀ p ∈ V, f (coords p) ≠ 0 → R p

theorem principal (req : Request V R) (hv : Hyp V) : ∃ f, Principal V R f := by
  cases req with
  | root =>
    obtain ⟨p,hp⟩ := hv.2.1.1
    exact ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,fun _ _ _ => trivial⟩
  | parent _ _ c => exact c

/-- Only geometric data, including the hypotheses of the relative step. -/
inductive Branch {n : ℕ} (V : Set (Point n)) : Prop
  | curve (e : AddDim V 1)
  | strict (e : AddDim V 2) (hs : Strict V)
  | relative {k : ℕ} {A : Rows k n} (e : AddDim V 2) (hl : Low V) (hm : Maximal V A)
      (hV : Hyp (imageClosure V A)) (hF : Fold (imageClosure V A))
      (hC : AddDim (imageClosure V A) 1)
      (lo : AtLeast V (joint A) (k+1)) (hi : ¬ AtLeast V (joint A) (k+2))

theorem branch_small (h : Branch V) : Small V := by
  cases h with
  | curve e =>
    rintro ⟨u,hu⟩
    let a : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
    refine e.2 ⟨a.trans u,?_⟩
    intro f hf hz x
    have hh := hu _ (hf.comp (fun t i => t (a i)) (fun _ => Poly.x _)) hz
    obtain ⟨y,hy⟩ := Function.Injective.surjective_comp_right (γ := ℂ) a.injective x
    exact (congrArg f hy.symm).trans (hh y)
  | strict e _ => exact e.2
  | relative e _ _ _ _ _ _ _ => exact e.2

theorem low_branch (s : Surface V) (h : Low V) : Branch V := by
  classical
  by_cases st : Strict V
  · exact .strict s.2.2 st
  obtain ⟨k,A,ha⟩ := saturation s st
  let P := fun r => ∃ B : Rows r n, Tight V B
  obtain ⟨B,hB⟩ := Nat.findGreatest_spec (P := P) ha.2.1.le ⟨A,ha⟩
  have hm : Maximal V B := ⟨hB,fun r hr C hC =>
    hr.not_ge (Nat.le_findGreatest (P := P) hC.2.1.le ⟨C,hC⟩)⟩
  obtain ⟨hv,hf⟩ := tight_projection s.1 hB
  obtain ⟨e,lo,hi⟩ := rank_step s h hm
  exact .relative s.2.2 h hm hv hf e lo hi

theorem base_branch (s : Surface V) (m : Minimal V A) : Branch (imageClosure V A) := by
  obtain ⟨hv,hf⟩ := tight_projection s.1 m.1.1
  rcases additive_dichotomy m.1.1.1 hv (projection_bound s m) with e|e
  · exact .curve e
  · apply low_branch ⟨hv,hf,e⟩
    exact fun r B hB => m.2 r hB.1.2.1 _ (full_transfer s m e hB)

def Failure :=
  ∃ n, 0 < n ∧ ∃ V : Set (Point n), Hyp V ∧ Fold V ∧ Branch V ∧
    ∃ R, Request V R ∧ (∃ f, Principal V R f) ∧ ¬Served V R

/-- An unconditional reduction. No analytic theorem or geometric
interface occurs as an argument. -/
theorem failure_iff : ¬ Target ↔ Failure := by
  classical
  constructor
  · rw [target_iff_fold]
    unfold FoldCase
    push Not
    rintro ⟨n,hn,V,hv,hf,hs,hno⟩
    have root (b : Branch V) : Failure :=
      ⟨n,hn,V,hv,hf,b,_,.root V,principal (.root V) hv,fun ⟨x,hx,_⟩ => hno ⟨x,hx⟩⟩
    rcases additive_dichotomy hn hv hs with e|e
    · exact root (.curve e)
    have s : Surface V := ⟨hv,hf,e⟩
    by_cases h : Low V
    · exact root (low_branch s h)
    have he : ∃ k, ∃ A : Rows k n, Full V A := by
      unfold Low at h
      push Not at h
      exact h
    obtain ⟨A,hA⟩ := Nat.find_spec he
    have hm : Minimal V A := ⟨hA,fun r hr B hB => Nat.find_min he hr ⟨B,hB⟩⟩
    obtain ⟨hw,hd⟩ := tight_projection hv hA.1
    have req := Request.parent s hm (product_open s hm)
    exact ⟨_,hA.1.1,_,hw,hd,base_branch s hm,_,req,principal req hw,fun hh =>
      hno (lift_back hh)⟩
  · rintro ⟨n,hn,V,hv,_,b,R,req,_,hno⟩ ht
    exact hno (serve_from_target ht hn hv (branch_small b) req)
end EAC.ResultI
end
