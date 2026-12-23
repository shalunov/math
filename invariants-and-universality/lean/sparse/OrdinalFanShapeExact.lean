module
public import ForestUnfoldingExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.WholeStar.OrdinalFans
noncomputable section
open Ordinal
variable {μ : Cardinal.{u}}

abbrev O (μ : Cardinal.{u}) := μ.ord.ToType
def code {μ : Cardinal.{u}} (a : O μ) : Ordinal.{u} := (Ordinal.ToType.toOrd a).val
abbrev Pos (μ : Cardinal.{u}) := {a : O μ // 0 < code a}
abbrev Letter (μ : Cardinal.{u}) := ULift.{u} (Fin 3) ⊕ O μ

theorem code_lt (a : O μ) : code a < μ.ord := (Ordinal.ToType.toOrd a).property

def below (a : Ordinal.{u}) (ha : a < μ.ord) : O μ := Ordinal.ToType.mk ⟨a,ha⟩
@[simp] theorem code_below (a : Ordinal.{u}) (ha : a < μ.ord) : code (below a ha) = a := by
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a,ha⟩)).val = a
  rw [OrderIso.symm_apply_apply]

theorem code_injective : Function.Injective (@code μ) :=
  fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)

variable (S : Set (Pos μ))

def valid : List (Letter μ) → Prop
  | [] => True
  | .inl _ :: t => t = []
  | .inr a :: [] => ∃ h : 0 < code a, (⟨a,h⟩ : Pos μ) ∈ S
  | .inr a :: (.inr b :: t) => code a < code b ∧ valid (.inr b :: t)
  | .inr _ :: (.inl _ :: _) => False

abbrev V := {l : List (Letter μ) // valid S l}

theorem valid_tail {a : Letter μ} {l : List (Letter μ)} (h : valid S (a :: l)) :
    valid S l := by
  cases a with
  | inl a =>
    change l = [] at h
    simp [h,valid]
  | inr a =>
    cases l with
    | nil => trivial
    | cons b l =>
      cases b with
      | inl _ => exact h.elim
      | inr _ => exact h.2

def root : V S := ⟨[],trivial⟩

def rank (x : V S) : ℕ := x.val.length

def child (x y : V S) : Prop := ∃ a, y.val = a :: x.val

def graph : SimpleGraph (V S) where
  Adj x y := child S x y ∨ child S y x
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := by
    rintro x (⟨a,h⟩|⟨a,h⟩)
    · have hh := congrArg List.length h
      simp at hh
    · have hh := congrArg List.length h
      simp at hh

theorem child_rank {x y : V S} (h : child S x y) : rank S y = rank S x + 1 := by
  obtain ⟨a,ha⟩ := h
  exact congrArg List.length ha

theorem child_unique_parent {x y z : V S} (hx : child S x z) (hy : child S y z) : x = y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact Subtype.ext (List.cons.inj (ha.symm.trans hb)).2

theorem child_ne {x y : V S} (h : child S x y) : x ≠ y := by
  intro he
  have hr := child_rank S h
  rw [he] at hr
  omega

theorem root_reach (x : V S) : (graph S).Reachable (root S) x := by
  rcases x with ⟨l,hl⟩
  cases l with
  | nil => exact .rfl
  | cons a l =>
    let t : V S := ⟨l,valid_tail S hl⟩
    exact (root_reach t).trans (Adj.reachable (G:=graph S) (Or.inl ⟨a,rfl⟩))
termination_by x.val.length

theorem connected : (graph S).Preconnected :=
  fun x y => (root_reach S x).symm.trans (root_reach S y)

theorem max_rank {l : List (V S)} (h : l ≠ []) : ∃ p ∈ l, ∀ q ∈ l, rank S q ≤ rank S p := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨p,hp,hMax⟩ := ih hl
      by_cases hA : rank S a ≤ rank S p
      · refine ⟨p,List.mem_cons_of_mem _ hp,fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hA
        · exact hMax q hq
      · refine ⟨a,List.mem_cons_self,fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact (hMax q hq).trans (le_of_not_ge hA)

theorem adj_le_rank {x y : V S} (h : (graph S).Adj x y) (hr : rank S y ≤ rank S x) :
    child S y x := by
  rcases h with h | h
  · have he := child_rank S h
    omega
  · exact h

theorem acyclic : CycleFree (graph S) := by
  intro x p hp
  obtain ⟨m,hm,hMax⟩ := max_rank S p.support_ne_nil
  let r := p.rotate m hm
  have hr : r.IsCycle := hp.rotate hm
  have hS : r.snd ∈ p.support := (mem_support_rotate_iff p m hm).mp (r.getVert_mem_support 1)
  have hP : r.penultimate ∈ p.support := (mem_support_rotate_iff p m hm).mp
    (r.getVert_mem_support (r.length-1))
  have hs := adj_le_rank S (r.adj_snd hr.not_nil) (hMax _ hS)
  have ht := adj_le_rank S (r.adj_penultimate hr.not_nil).symm (hMax _ hP)
  exact hr.snd_ne_penultimate (child_unique_parent S hs ht)

theorem cardinal_bound (hμ : ℵ₀ ≤ μ) : Cardinal.mk (V S) ≤ μ := by
  apply (Cardinal.mk_subtype_le _).trans
  rw [Cardinal.mk_list_eq_max,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,
    Cardinal.mk_ord_toType,Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast,
    add_comm,Cardinal.add_eq_left hμ ((by simp : ((3 : ℕ) : Cardinal.{u}) ≤ ℵ₀).trans hμ),
    max_eq_right hμ]

#print axioms acyclic
#print axioms cardinal_bound
end
end IU.Root.BlockIncidence.WholeStar.OrdinalFans
