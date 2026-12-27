import IU631Compare
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace PairTest
open IU622F (Signal DenseAt cantor CantorDomain)
variable {U V W : N M} {R : Real M}


theorem rect {x y : Real M} {w : N M}
    (l : Extends (look w 0) x) (r : Extends (look w 1) y) :
    IU622F.Rect M 1 (oneRow x) (cantor y) w := by
  refine ⟨?_,(fits _ _).mpr r⟩
  intro i hi
  rw [beforeOne hi,readRowZero,fits]
  exact l

theorem meets {x y a : Real M} (h : Through a x y) :
    IU622F.Meets M 1 a (oneRow x) (cantor y) := by
  intro j
  obtain ⟨w,s,l,r⟩ := h j
  exact ⟨w,s,rect l r⟩

/-- One chart suffices for comparing a pair of index values. A reversal
of the input coordinates gives a second test in the same vertical section. -/
theorem twoOrders {C G : M.obj} (ad : AD M) (hc : CantorDomain M C) :
    ∃ (v : N M) (a : Real M), DenseAt 1 a ∧
      ∀ x y, Through a (reset (look v 0) x) (reset (look v 1) y) →
        Through a (reset (look v 0) y) (reset (look v 1) x) →
        (IU622F.fiber M G M.empty (oneRow (reset (look v 0) x))
          (cantor (reset (look v 1) y)) ↔
         IU622F.fiber M G M.empty (oneRow (reset (look v 0) y))
          (cantor (reset (look v 1) x))) := by
  have good (x y : Real M) : IU622F.Chosen M C 1 (oneRow x) (cantor y) :=
    ⟨rowMap hc x,(hc _).mpr (IU622F.cantor_ok y)⟩
  rcases IU622F.category_case ad hc G M.empty 1 with ⟨a,d,e⟩|⟨v,a,d,e⟩
  · have bad (x y : Real M) (t : Through a x y) :
        ¬ IU622F.fiber M G M.empty (oneRow x) (cantor y) := by
      intro g
      obtain ⟨j,h⟩ := e _ _ (good x y).1 (good x y).2 g
      obtain ⟨w,s,u⟩ := meets t j
      exact h _ s u
    exact ⟨0,a,d,fun _ _ r s => iff_of_false (bad _ _ r) (bad _ _ s)⟩
  · have yes (x y : Real M)
        (t : Through a (reset (look v 0) x) (reset (look v 1) y)) :=
      e _ _ (good _ _) (rect (w:=v) (resetFits _ _) (resetFits _ _)) (meets t)
    exact ⟨v,a,d,fun _ _ r s => iff_of_true (yes _ _ r) (yes _ _ s)⟩

theorem index_constancy {κ : M.obj} (ad : AD M) (l : Linear M κ) : SingleLaw M κ := by
  intro f hf index inv
  obtain ⟨C,hc⟩ := cantorSet M
  obtain ⟨G,eq⟩ := compareGraph κ hf
  obtain ⟨v,a,d,h⟩ := twoOrders (G:=G) ad hc
  obtain ⟨a',d',e⟩ := reflected d v
  obtain ⟨x,T,u,s⟩ := vertical d' hc
  refine ⟨f x,T,u,?_⟩
  intro y pass
  obtain ⟨p,q⟩ := throughBoth e (s y pass)
  have r := h x y p q
  rw [eq,eq,inv _ _ (resetTail _ _),inv _ _ (resetTail _ _),
    inv _ _ (resetTail _ _),inv _ _ (resetTail _ _),symmetric κ (f y) (f x)] at r
  rcases oneOf (b:=f y) l (index x) with g|g
  · exact (r.mp g).symm.trans g
  · exact g.symm.trans (r.mpr g)

end PairTest
end IU631FO
