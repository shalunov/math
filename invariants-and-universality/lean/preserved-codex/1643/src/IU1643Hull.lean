import IU1643Ground
import Mathlib.Tactic.DeriveCountable

namespace InvariantsUniversality.FixedMoving.FOL
open Cardinal Order T F
noncomputable section
open scoped Classical

deriving instance Countable for T, F
abbrev V := Z.{0}
def envOf : List V → Env.{0}
  | [] => fun _ => ∅
  | x :: l => push x (envOf l)

def inside (M : Set V) : List V → F → Prop
  | _, bot => False
  | l, mem x y => ev (envOf l) x ∈ ev (envOf l) y
  | l, eq x y => ev (envOf l) x = ev (envOf l) y
  | l, imp p q => inside M l p → inside M l q
  | l, all p => ∀ x ∈ M, inside M (x :: l) p

def elem (M : Set V) (l : List V) := ∀ x ∈ l, x ∈ M

structure Elementary (M : Set V) : Prop where
  terms : ∀ l, elem M l → ∀ t, ev (envOf l) t ∈ M
  truth : ∀ l, elem M l → ∀ p, inside M l p ↔ sat (envOf l) p

def sk (l : List V) (p : F) : V :=
  if h : ∃ x, ¬sat (push x (envOf l)) p then h.choose else ∅

theorem elementary_of_closed (M : Set V)
    (term : ∀ l, elem M l → ∀ t, ev (envOf l) t ∈ M)
    (wit : ∀ l, elem M l → ∀ p, sk l p ∈ M) : Elementary M := by
  refine ⟨term,?_⟩
  intro l hl p
  induction p generalizing l with
  | bot | mem | eq => exact Iff.rfl
  | imp _ _ a b => exact imp_congr (a l hl) (b l hl)
  | all p ih =>
    have sub (x) (hx : x ∈ M) : elem M (x::l) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hl y hy
    constructor
    · intro he
      by_contra h
      have bad : ∃ x, ¬sat (push x (envOf l)) p := not_forall.mp h
      have good := (ih _ (sub _ (wit l hl p))).mp (he _ (wit l hl p))
      rw [envOf,sk,dite_eq_left bad] at good
      exact bad.choose_spec good
    · exact fun h x hx => (ih _ (sub x hx)).mpr (h x)

abbrev Rule := List V → Set V
def FiniteArity (r : Rule) := ∀ l, (r l).Countable
def ClosedUnder (M : Set V) (r : Rule) := ∀ l, elem M l → r l ⊆ M

def step (r : Rule) (S : Set V) : Set V :=
  S ∪ ⋃ l : List S, r (l.map Subtype.val)

def hierarchy (r : Rule) (S : Set V) : ℕ → Set V
  | 0 => S
  | n+1 => step r (hierarchy r S n)

theorem hull (r : Rule) (hr : FiniteArity r) (S : Set V) (hs : S.Countable) :
    ∃ M : Set V, M.Countable ∧ S ⊆ M ∧ ClosedUnder M r := by
  let u := hierarchy r S
  have inc : Monotone u := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have small (n : ℕ) : (u n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have : Countable (u n) := ih.to_subtype
      exact ih.union (Set.countable_iUnion (fun l : List (u n) => hr (l.map Subtype.val)))
  refine ⟨⋃ n, u n, Set.countable_iUnion small,Set.subset_iUnion u 0,?_⟩
  intro l hl
  have bound : ∃ n, elem (u n) l := by
    induction l with
    | nil => exact ⟨0,by simp [elem]⟩
    | cons x l ih =>
      obtain ⟨m,hm⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hl x List.mem_cons_self)
      refine ⟨max m n,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact inc (le_max_right ..) hn
      · exact inc (le_max_left ..) (hm _ hy)
  obtain ⟨n,hn⟩ := bound
  let L : List (u n) := l.attach.map fun z => ⟨z.val,hn _ z.property⟩
  have eqL : L.map Subtype.val = l := by simp [L,Function.comp_def]
  intro x hx
  apply Set.mem_iUnion.mpr
  refine ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨L,?_⟩)⟩
  rw [eqL]
  exact hx

theorem countable_elementary (r : Rule) (hr : FiniteArity r) (S : Set V) (hs : S.Countable) :
    ∃ M : Set V, M.Countable ∧ S ⊆ M ∧ ClosedUnder M r ∧ Elementary M := by
  let a (l : List V) := r l ∪ Set.range (ev (envOf l)) ∪ Set.range (sk l)
  obtain ⟨M,hM,s,h⟩ := hull a (fun l => ((hr l).union (Set.countable_range _)).union
    (Set.countable_range _)) S hs
  exact ⟨M,hM,s,fun l hl _ hx => h l hl (Or.inl (Or.inl hx)),
    elementary_of_closed M (fun l hl t => h l hl (Or.inl (Or.inr ⟨t,rfl⟩)))
      (fun l hl p => h l hl (Or.inr ⟨p,rfl⟩))⟩

def ModelsGround (M : Set V) := ∀ p, GroundTheory p → ∀ l, elem M l → inside M l p

theorem ground_model (g : Iteration.GCH) {M : Set V} (h : Elementary M) : ModelsGround M :=
  fun p hp l hl => (h.truth l hl p).mpr (ground_satisfies g p hp _)

end
end InvariantsUniversality.FixedMoving.FOL
