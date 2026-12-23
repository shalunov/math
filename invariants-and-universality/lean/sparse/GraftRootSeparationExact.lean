module
public import PacketGraftExact

@[expose] public section
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketGraft
noncomputable section
variable {I : Type u} {X B : I → Type u} (D : Graft I X B)

def startOf (i : I) : I :=
  match _h : D.up i with
  | none => i
  | some a => startOf a.1
termination_by D.index i
decreasing_by exact D.proper _h

theorem start_of_none {i : I} (h : D.up i = none) : startOf D i = i := by
  rw [startOf,h]

theorem start_of_some {i j : I} {x : D.Owned j} (h : D.up i = some ⟨j,x⟩) :
    startOf D i = startOf D j := by
  rw [startOf,h]

theorem start_none (i : I) : D.up (startOf D i) = none := by
  induction hi : D.index i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases hu : D.up i with
    | none => rwa [start_of_none D hu]
    | some x =>
      rcases x with ⟨j,x⟩
      rw [start_of_some D hu]
      exact ih _ ((D.proper hu).trans_eq hi) _ rfl

theorem point_start (i : I) (x : X i) :
    startOf D (D.pointIn i x).1 = startOf D i := by
  by_cases he : some x = D.port i
  · cases h : D.up i with
    | none => exact (by simpa [h] using D.exists_up he : False).elim
    | some y =>
      rcases y with ⟨j,y⟩
      have hh : D.pointIn i x = ⟨j,y⟩ := Option.some.inj ((D.point_external he).symm.trans h)
      rw [hh,start_of_some D h]
  · rw [show D.pointIn i x = ⟨i,⟨x,he⟩⟩ from D.point_owned ⟨x,he⟩]

theorem adj_start {x y : D.Points} (h : D.gluedSystem.graph.Adj x y) :
    startOf D x.1 = startOf D y.1 := by
  obtain ⟨⟨i,t⟩,h⟩ := iSup_adj.mp h
  obtain ⟨u,v,_,hu,hv⟩ := (SimpleGraph.map_adj (D.pointIn i) _ _ _).mp h
  rw [← hu,← hv,point_start,point_start]

theorem reach_start {x y : D.Points} (h : D.gluedSystem.graph.Reachable x y) :
    startOf D x.1 = startOf D y.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih => exact (adj_start D h).trans ih

theorem start_natural {J : Type u} {Y C : J → Type u} (E : Graft J Y C)
    (f : I → J)
    (h₀ : ∀ i, D.up i = none → E.up (f i) = none)
    (h₁ : ∀ i j x, D.up i = some ⟨j,x⟩ →
      ∃ y : E.Owned (f j), E.up (f i) = some ⟨f j,y⟩)
    (i : I) :
    startOf E (f i) = f (startOf D i) := by
  induction hi : D.index i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases h : D.up i with
    | none => rw [start_of_none D h,start_of_none E (h₀ i h)]
    | some a =>
      rcases a with ⟨j,x⟩
      obtain ⟨y,hy⟩ := h₁ i j x h
      rw [start_of_some E hy,start_of_some D h]
      exact ih _ ((D.proper h).trans_eq hi) _ rfl

#print axioms start_natural
#print axioms reach_start
end
end IU.Root.BlockIncidence.PacketGraft
