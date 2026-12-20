module
public import SKFEndpoints

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

open Matrix

def pinList (l : List ℝ) : Plan 1 := l.map fun r => (r,fun x => (SK.s x 0 : ℂ))
def pinWord (l : List ℝ) (p : History 1) : ℝ := (l.map (spin p 0)).prod

theorem pins_observe (l : List ℝ) (p : History 1) :
    observe (spinPath p) (pinList l) = (pinWord l p : ℂ) := by
  induction l with
  | nil => simp [pinList,observe,pinWord]
  | cons r l ih =>
    change (spin p 0 r : ℂ) * observe (spinPath p) (pinList l) = _
    rw [ih]; simp [pinWord]

theorem pins_ordered (l : List ℝ) (h : l.Pairwise (· ≤ ·))
    (ab : a ≤ b) (j : ∀ r ∈ l, r ∈ Set.Icc a b) : ordered b a (pinList l) := by
  induction l generalizing a with
  | nil => exact ab
  | cons r l ih =>
    obtain ⟨d,e⟩ := List.pairwise_cons.mp h
    obtain ⟨v,z⟩ := j _ List.mem_cons_self
    exact ⟨v,ih e z fun t ht => ⟨d t ht,(j t (List.mem_cons_of_mem _ ht)).2⟩⟩

theorem pin_translate (l : List ℝ) (d : ℝ) (Γ a b : ℝ) :
    markedM 0 Γ (b+d) (a+d) (pinList (l.map (· + d))) =
      markedM 0 Γ b a (pinList l) := by
  induction l generalizing a with
  | nil => simp [pinList,markedM,propM]
  | cons t l ih =>
    change propM 0 Γ (a+d) (t+d) * (diagonal (fun x => (SK.s x 0 : ℂ)) * markedM 0 Γ (b+d) (t+d) (pinList (l.map (·+d)))) =
      propM 0 Γ a t * (diagonal (fun x => (SK.s x 0 : ℂ)) * markedM 0 Γ b t (pinList l))
    rw [ih]; simp [propM]

def cutAt (β a t : ℝ) := if t ≤ a then t+(β-a) else t+(-a)

theorem pin_cut_matrix (l r : List ℝ) (Γ β a : ℝ) :
    trace (markedM 0 Γ β 0 (pinList l ++ pinList r)) =
      trace (markedM 0 Γ β 0
        (pinList (r.map (· + -a)) ++ pinList (l.map (· + (β-a))))) := by
  have u := pin_translate l (β-a) Γ 0 a
  have v := pin_translate r (-a) Γ a β
  rw [show a+(β-a)=β by ring,zero_add] at u
  rw [add_neg_cancel,← sub_eq_add_neg] at v
  rw [marked_split 0 Γ _ a,marked_split 0 Γ _ (β-a),u,v,trace_mul_comm]

theorem pin_cut_trace (hg : 0 ≤ Γ) (ha : a ∈ Set.Icc 0 β)
    (l r : List ℝ) (hl : l.Pairwise (· ≤ ·)) (hr : r.Pairwise (· ≤ ·))
    (il : ∀ x ∈ l, x ∈ Set.Icc 0 a) (ir : ∀ x ∈ r, x ∈ Set.Ioc a β) :
    (∫ p, pinWord (l++r) p ∂freeLoops 1 Γ β) =
      ∫ p, pinWord ((l++r).map (cutAt β a)) p ∂freeLoops 1 Γ β := by
  have h := ha.1.trans ha.2
  have e : l.map (cutAt β a) = l.map (· + (β-a)) :=
    List.map_congr_left fun x hx => if_pos (il x hx).2
  have f : r.map (cutAt β a) = r.map (· + -a) :=
    List.map_congr_left fun x hx => if_neg (ir x hx).1.not_ge
  let L := l.map (· + (β-a))
  let R := r.map (· + -a)
  have j : ordered (β-a) 0 (pinList R) := by
    refine pins_ordered R (List.pairwise_map.mpr (hr.imp (fun he => add_le_add_left he _))) (sub_nonneg.mpr ha.2) ?_
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,m⟩ := ir x hx
    constructor <;> linarith
  have k : ordered β (β-a) (pinList L) := by
    refine pins_ordered L (List.pairwise_map.mpr (hl.imp (fun he => add_le_add_left he _))) (sub_le_self _ ha.1) ?_
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,m⟩ := il x hx
    constructor <;> linarith
  have b (p) : pinWord ((l++r).map (cutAt β a)) p = pinWord (R++L) p := by
    rw [List.map_append,e,f]
    simp only [pinWord,List.map_append,List.prod_append]; exact mul_comm _ _
  have c (x y : List ℝ) : pinList (x++y) = pinList x ++ pinList y := List.map_append
  apply Complex.ofReal_injective
  simp_rw [b, ← integral_complex_ofReal, ← pins_observe,c,freeLoops]
  rw [ordered_trace _ hg h (order_split _ a _ (pins_ordered _ hl ha.1 il)
    (pins_ordered _ hr ha.2 fun x hx => Ioc_subset_Icc_self (ir x hx))),
    ordered_trace _ hg h (order_split _ (β-a) _ j k),pin_cut_matrix l r Γ β a]

-- REPORTS
end SK
end
end
#check SK.pins_observe
#print axioms SK.pins_observe
#check SK.pins_ordered
#print axioms SK.pins_ordered
#check SK.pin_translate
#print axioms SK.pin_translate
#check SK.pin_cut_matrix
#print axioms SK.pin_cut_matrix
#check SK.pin_cut_trace
#print axioms SK.pin_cut_trace
