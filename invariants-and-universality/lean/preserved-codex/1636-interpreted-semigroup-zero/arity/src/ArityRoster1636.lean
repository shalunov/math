import ArityGraph1636
import ExtensionArity1636

/-! Roster calculus. The index of a list can move over an arbitrary
antichain. Finite ordinals have the expected roster in every quotient. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A J K : Type} [CompleteBooleanAlgebra A]
    {I D : Name A} {r : J → Name A} {s : K → Name A}

theorem Listing.as_list (h : Listing I r) (V : Ultra A) :
    obj V I = obj V (listName r) := by
  refine ext V fun x => ?_
  obtain ⟨a,rfl⟩ := onto V x
  rw [mem_obj,mem_obj,h.covers,list_mem]

theorem Listing.every (h : Listing I r)
    {S : ∀ V : Ultra A, Obj V → Prop}
    (hl : ∀ x : Name A, Local (fun V => S V (obj V x)))
    (g : ∀ j V, S V (obj V (r j))) :
    ∀ V, ∀ x ∈ obj V I, S V x := by
  intro V
  rw [h.as_list V]
  exact Local.list r hl g V

def cross (r : J → Name A) (s : K → Name A) (u : J × K) := pair (r u.1) (s u.2)

theorem Listing.crossed (h : Listing I r) (k : Listing D s) :
    Listing (prodName I D) (cross r s) := by
  constructor
  · intro z
    apply truth_eq
    intro V
    rw [← mem_obj,← prod_obj,h.as_list V,k.as_list V,prod_obj,mem_obj]
    simp only [prodName,listName,mem,idx,weight,item,top_inf_eq,cross]
  rintro ⟨i,j⟩ ⟨a,b⟩ ne
  simp only [cross,canonicalPair_beq_eq]
  by_cases e : i = a
  · subst a
    rw [k.apart j b (fun f => ne (by rw [f])),inf_bot_eq]
  · rw [h.apart i a e,bot_inf_eq]

def position (n : ℕ) (i : Fin n) : Name A := vn i.val

theorem finite_positions (V : Ultra A) (n : ℕ) (x : Obj V) (h : x ∈ obj V (vn n)) :
    ∃ i : Fin n, x = obj V (position n i) := by
  induction n with
  | zero => exact (not_null V x h).elim
  | succ n ih =>
    change x ∈ obj V (insertTop (vn n) (vn n)) at h
    rw [← adj_at,mem_adj] at h
    rcases h with e|e
    · exact ⟨Fin.last n,e⟩
    · obtain ⟨i,hi⟩ := ih e
      exact ⟨i.castSucc,hi⟩

theorem position_list (n : ℕ) : Listing (vn n : Name A) (position n) := by
  refine ⟨fun x => le_antisymm (detected fun V hx => ?_) ?_,fun i j ne =>
    finite_list.apart i.val j.val (fun e => ne (Fin.ext e))⟩
  · obtain ⟨i,hi⟩ := finite_positions V n (obj V x) hx
    exact V.up (le_iSup (fun j => beq x (position n j)) i) ((eq_obj V).mp hi)
  · exact iSup_le fun i => member (revN le_rfl) (numeral_in i.isLt)

theorem zip_point (V : Ultra A) (r t : J → Name A) (j : J) :
    Edge (obj V (zipName r t)) (obj V (r j)) (obj V (t j)) :=
  (edge_obj V ..).mpr (V.up (zip_one _ _ j _ _ reflN reflN) V.top)
end IU.Model1636.Extension
