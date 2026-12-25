import IUHaydonBase

/-! Well-founded recursion on the first uncountable ordinal. Each step
uses only the earlier spaces and their laws and the fixed CH calendar. -/

open Set MeasureTheory
open scoped Cardinal
namespace Haydon
noncomputable section

variable (c : Calendar) (b : Branch) (i : Index) (V : Iio i → Node)

def reads (v : Node) (a : Iio i) := v.read a.val (V a).out

structure Step (v : Node) : Prop where
  base : IsBase V v.s (reads i V v)
  branch : v.φ = (b v.s v.F).val
  avoid : Avoid V c v.s (reads i V v) v.F

theorem can_step (h : Coherent Subtype.val V) : ∃ v, Step c b i V v := by
  classical
  obtain ⟨s,q,hq⟩ := make_base V h
  obtain ⟨F,hf,hd,hm,ha⟩ := choose_closed V c s q hq
  let read (j : Index) (T : Stage) : C(s.X,T.X) :=
    if u : j < i then
      if e : (V ⟨j,u⟩).out = T then e ▸ q ⟨j,u⟩
      else ContinuousMap.const _ (Classical.arbitrary T.X)
    else ContinuousMap.const _ (Classical.arbitrary T.X)
  let v : Node := ⟨s,F,hf,hd,hm,(b s F).val,(b s F).property,read⟩
  have he : reads i V v = q := by
    funext a
    change read a.val (V a).out = q a
    simp [read,show a.val < i from a.property]
  refine ⟨v, ?_, rfl, ?_⟩
  · rw [he]; exact hq
  · rw [he]; exact ha

theorem node_exists : Nonempty Node := by
  obtain ⟨F,h⟩ := Cantor.first_zero
  exact ⟨Stage.cantor, F, h.closed, h.nowhereDense, h.large, fun _ => false, h.branch,
    fun _ T => ContinuousMap.const _ (Classical.arbitrary T.X)⟩

def nextNode : Node := by
  classical
  exact if h : Coherent Subtype.val V then (can_step c b i V h).choose
    else Classical.choice node_exists

def tower : Index → Node :=
  wellFounded_lt.fix fun i prev => nextNode c b i (fun a => prev a.val a.property)

variable {c b i V} {v : Node}

namespace Step
variable (h : Step c b i V v)
include h

theorem onto (a : Iio i) : Function.Surjective (link a.val (V a) v) :=
  (h.base.onto a).comp v.forget_onto

theorem push (a : Iio i) : v.out.μ.map (link a.val (V a) v) = (V a).out.μ := by
  change v.out.μ.map (reads i V v a ∘ v.forget) = _
  rw [← Measure.map_map (reads i V v a).continuous.measurable v.forget.continuous.measurable,
    v.forget_map, h.base.push]

theorem comp (a d : Iio i) (had : a < d) (x : v.out.X) :
    link a.val (V a) (V d) (link d.val (V d) v x) = link a.val (V a) v x :=
  h.base.comp a d had (v.forget x)
end Step

variable (c b)
theorem tower_step (i : Index) :
    Step c b i (fun a => tower c b a.val) (tower c b i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h : Coherent Subtype.val (fun a : Iio i => tower c b a.val) := by
      constructor
      · exact fun a d had => (ih d.val d.property).onto ⟨a.val,had⟩
      · exact fun a d had => (ih d.val d.property).push ⟨a.val,had⟩
      · exact fun a d k had hdk =>
          (ih k.val k.property).comp ⟨a.val,had.trans hdk⟩ ⟨d.val,hdk⟩ had
    have eq : tower c b i = nextNode c b i (fun a => tower c b a.val) :=
      WellFounded.fix_eq _ _ _
    rw [eq]
    unfold nextNode
    simp only [h, ↓reduceDIte]
    exact (can_step c b i _ h).choose_spec

theorem tower_coherent : Coherent id (tower c b) where
  onto i j h := (tower_step c b j).onto ⟨i,h⟩
  push i j h := (tower_step c b j).push ⟨i,h⟩
  comp i j k h g := (tower_step c b k).comp ⟨i,h.trans g⟩ ⟨j,g⟩ h

theorem tower_exists (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ c : Calendar, ∃ V : Index → Node, Coherent id V ∧
      ∀ i, Step c b i (fun a => V a.val) (V i) := by
  obtain ⟨c⟩ := exists_calendar ch
  exact ⟨c,tower c b,tower_coherent c b,tower_step c b⟩

#print axioms can_step
#print axioms tower_step
#print axioms tower_coherent
#print axioms tower_exists
end
end Haydon
