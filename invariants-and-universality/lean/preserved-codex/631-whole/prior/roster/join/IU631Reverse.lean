import IU631Overwrite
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


/-- A challenge at v with the two requested prefixes s,t. -/
def Request (a : Real M) (v j s t : N M) :=
  ∃ w, Signal a j w ∧ Ensures (look v 0) (look w 0) s ∧ Ensures (look v 1) (look w 1) t

theorem demand {a : Real M} (d : DenseAt 1 a) (v j s t : N M) :
    ∃ l r, Request a v j l r ∧ Pre s l ∧ Pre t r := by
  obtain ⟨w,u,k⟩ := d j (two (merge (look v 0) s) (merge (look v 1) t))
  have left := k 0 (ltS.mpr (zle _))
  have right := k 1 (next _)
  rw [leftTwo] at left
  rw [rightTwo] at right
  exact ⟨_,_,⟨w,u,extendRequest left,extendRequest right⟩,preMerge _ _,preMerge _ _⟩

def Both (a : Real M) (v j w : N M) :=
  (lo j = 0 ∧ Request a v (hi j) (look w 0) (look w 1)) ∨
  (lo j ≠ 0 ∧ Request a v (hi j) (look w 1) (look w 0))

theorem reverseSignal (a : Real M) (v : N M) :
    ∃ b, ∀ j w, Signal b j w ↔ Both a v j w := by
  let F := fun t => ∃ j w, (cp j w).v = t ∧ Both a v j w
  have d : D (base M) F := by
    unfold F Both Request Signal Ensures
    wordsM
  obtain ⟨s,e⟩ := sep M.omega d
  refine ⟨⟨s,fun u hu => ((e u).mp hu).1⟩,?_⟩
  intro j w
  rw [Signal,e]
  constructor
  · rintro ⟨_,i,t,h,u⟩
    obtain ⟨rfl,rfl⟩ := cp_inj (N.ext h)
    exact u
  · exact fun k => ⟨(cp j w).ok,j,w,rfl,k⟩

theorem reflected {a : Real M} (d : DenseAt 1 a) (v : N M) :
    ∃ b, DenseAt 1 b ∧ ∀ j w, Signal b j w ↔ Both a v j w := by
  obtain ⟨b,h⟩ := reverseSignal a v
  refine ⟨b,?_,h⟩
  intro j u
  by_cases e : lo j = 0
  · obtain ⟨l,r,k,s,t⟩ := demand d v (hi j) (look u 0) (look u 1)
    exact ⟨two l r,(h _ _).mpr (.inl ⟨e,by rw [leftTwo,rightTwo];exact k⟩),preTwo s t⟩
  · obtain ⟨l,r,k,s,t⟩ := demand d v (hi j) (look u 1) (look u 0)
    exact ⟨two r l,(h _ _).mpr (.inr ⟨e,by rw [rightTwo,leftTwo];exact k⟩),preTwo t s⟩

def Through (a x y : Real M) :=
  ∀ j, ∃ w, Signal a j w ∧ Extends (look w 0) x ∧ Extends (look w 1) y

theorem throughBoth {a b x y : Real M} {v : N M}
    (e : ∀ j w, Signal b j w ↔ Both a v j w) (t : Through b x y) :
    Through a (reset (look v 0) x) (reset (look v 1) y) ∧
    Through a (reset (look v 0) y) (reset (look v 1) x) := by
  constructor
  · intro j
    obtain ⟨w,g,l,r⟩ := t (cp 0 j)
    rw [e,Both,lo_cp,hi_cp] at g
    obtain ⟨w',q,s,u⟩ := (g.resolve_right fun h => h.1 rfl).2
    exact ⟨w',q,ensure s l,ensure u r⟩
  · intro j
    obtain ⟨w,g,l,r⟩ := t (cp 1 j)
    rw [e,Both,lo_cp,hi_cp] at g
    obtain ⟨w',q,s,u⟩ := (g.resolve_left fun h => nz h.1).2
    exact ⟨w',q,ensure s r,ensure u l⟩
end PairTest
end IU631FO
