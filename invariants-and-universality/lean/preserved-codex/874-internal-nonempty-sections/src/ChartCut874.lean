import ChartIso874
import FairLink874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a : B.obj}

include z
theorem enumeration (hi : finite B.toSets I) (ne : ∃ i, B.mem i I) :
    ∃ (k : N B) (e : B.obj), Rows B I e k := by
  obtain ⟨k,h,e,m,p,q⟩ := hi
  obtain ⟨i,w⟩ := ne
  have pos : (0 : N B) < (⟨k,h⟩ : N B) := by
    rcases zle (⟨k,h⟩ : N B) with t|t
    · have u := (m.2 _ w).1
      rw [← show B.empty = k from congrArg N.v t] at u
      exact False.elim (z.empty_spec _ u)
    · exact t
  exact ⟨_,e,pos,m,p,q⟩

theorem join_cut (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (ht : maps B.toSets T B.two E) (b : Blocks B k T L)
    (hx : B.Map x B.omega B.two) (hy : B.Map y L B.two)
    (l : B.sub n.v T) :
    same B.toSets I (spread k I e B.omega x) (spread k I e T y) n.v ↔
      IU874.initial B.toSets x y (times k n).v := by
  have u := (spread_value z r (allBlocks _) hc hx).2
  have v := (spread_value z r b ht hy).2
  constructor
  · intro q d hd
    obtain ⟨a,j,p,w,rfl⟩ := loc_onto z r (nBlocks z r.pos n) hd
    exact (u a p j (z.omega_trans _ n.ok _ w)).symm.trans
      ((q a p j w).trans (v a p j (l _ w)))
  · intro q a ha j hj
    exact (u a ha j (z.omega_trans _ n.ok _ hj)).trans
      ((q _ (loc_in z r (nBlocks z r.pos n) ha hj)).trans (v a ha j (l _ hj)).symm)

theorem word_cut (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (ht : maps B.toSets n.v B.two E) (hx : B.Map x B.omega B.two)
    (hy : B.Map y (times k n).v B.two) :
    same B.toSets I (spread k I e B.omega x) (spread k I e n.v y) n.v ↔
      B.sub y x := by
  rw [join_cut z r hc ht (nBlocks z r.pos n) hx hy (n:=n) (fun _ => id)]
  constructor
  · intro h t m
    obtain ⟨i,p,rfl⟩ := hy.1 _ m
    rw [← h _ p]
    exact (hx.2 _ (z.omega_trans _ (times k n).ok _ p)).2
  · exact fun h i p => z.app_eq hx (h _ (hy.2 _ p).2)

theorem gather_cut (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (hx : B.Map x I C) (hy : B.Map y I C) (n : N B) :
    same B.toSets I x y n.v ↔ IU874.initial B.toSets
      (gather k I e B.omega B.omega x) (gather k I e B.omega B.omega y) (times k n).v := by
  have t := join_cut z r hc hc (allBlocks _) (gather_value z r (allBlocks _) hc hx).1
    (gather_value z r (allBlocks _) hc hy).1 (n:=n) (z.omega_trans _ n.ok)
  rw [spread_gather z r (allBlocks _) hc hx,spread_gather z r (allBlocks _) hc hy] at t
  exact t

#print axioms enumeration
#print axioms join_cut
#print axioms word_cut
#print axioms gather_cut
end IU874.Link
