import Hierarchy824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p G a X : M.obj}

theorem produced_sub (u : produced M p X a) : M.sub a X := by
  obtain ⟨_,_,_,_,e⟩ := u
  exact fun x m => ((e x).mp m).1

include h
theorem collect (p : M.obj) (o : M.Ordinal a) (ih : ∀ i, M.mem i a → realized M p i) :
    ∃ G, graph M p a G := by
  let q := someQ (both (F.levelF 3 4 5 2 0) (ord 1 2 0))
  let s := push M.omega (push M.empty fun _ => p)
  have e : ∀ i t, q.holds M.mem (push t (push i s)) ↔
      ∃ Y, level M p i Y ∧ t = M.ordered i Y := by
    intro i t
    have u := fun Y => F.level_ok h (push Y (push t (push i s))) 3 4 5 2 0 rfl rfl
    simp only [q,some_ok,both_ok,u,ord_ok _ h,push,s]
  obtain ⟨G,t⟩ := h.replacement q s a (by
    intro i m
    obtain ⟨Y,y⟩ := ih i m
    refine ⟨_,(e _ _).mpr ⟨Y,y,rfl⟩,?_⟩
    intro t z
    obtain ⟨Z,b,rfl⟩ := (e _ _).mp z
    rw [level_unique h p i (ZF.downward o m) _ _ b y])
  refine ⟨G,?_⟩
  intro x
  rw [t]
  simp only [e]
  constructor
  · exact fun ⟨i,m,Y,u,k⟩ => ⟨i,Y,m,u,k⟩
  · exact fun ⟨i,Y,m,u,k⟩ => ⟨i,m,Y,u,k⟩

theorem graph_iff (g : graph M p a G) (i Y : M.obj) :
    M.atPair G i Y ↔ M.mem i a ∧ level M p i Y := by
  constructor
  · intro e
    obtain ⟨j,Z,m,u,k⟩ := (g _).mp e
    obtain ⟨rfl,rfl⟩ := h.ordered_inj k
    exact ⟨m,u⟩
  · exact fun ⟨m,u⟩ => (g _).mpr ⟨i,Y,m,u,rfl⟩

theorem stage_unfold (o : M.Ordinal a) (x : level M p a X) (t : M.obj) :
    M.mem t X ↔ ∃ i Y, M.mem i a ∧ level M p i Y ∧ produced M p Y t := by
  obtain ⟨G,g,u⟩ := x
  rw [(g _ _ u).2]
  constructor
  · exact fun ⟨i,Y,m,q,k⟩ => ⟨i,Y,m,⟨_,g,q⟩,k⟩
  · rintro ⟨i,Y,m,q,k⟩
    obtain ⟨Z,b⟩ := (g _ _ u).1 _ m
    obtain rfl := level_unique h p i (ZF.downward o m) Y Z q ⟨_,g,b⟩
    exact ⟨i,Y,m,b,k⟩

theorem accum_exists (p G a : M.obj) :
    ∃ X, ∀ x, M.mem x X ↔ accum M p G a x := by
  obtain ⟨X,q⟩ := h.separation (F.accumF 1 2 3 4 5 0)
    (push M.omega (push M.empty (push p (push G fun _ => a))))
    (M.power (M.sUnion (M.sUnion (M.sUnion G))))
  refine ⟨X,?_⟩
  intro x
  rw [q,F.accum_ok h _ _ _ _ _ _ _ rfl rfl]
  refine ⟨And.right,fun t => ⟨(h.power_spec ..).mpr ?_,t⟩⟩
  obtain ⟨i,Y,_,e,z⟩ := t
  exact fun j m => (h.union_spec ..).mpr ⟨Y,h.bound e,produced_sub z j m⟩

theorem level_exists (p : M.obj) : ∀ a, M.Ordinal a → realized M p a := by
  refine ordinal_induction h (realized M p) (someQ (F.levelF 2 3 4 1 0))
    (push M.omega (push M.empty fun _ => p)) ?_ ?_
  · intro a
    rw [some_ok]
    exact exists_congr fun _ => F.level_ok h _ _ _ _ _ _ rfl rfl
  intro a o ih
  obtain ⟨G,g⟩ := collect h p o ih
  obtain ⟨X,z⟩ := accum_exists h p G a
  obtain ⟨H,e⟩ := Rank.adj h G a X
  have cut : ∀ i, M.mem i a → ∀ Y, M.atPair H i Y ↔ level M p i Y := by
    intro i m Y
    rw [e,graph_iff h g]
    have ne : i ≠ a := fun u => h.no_loop a (u ▸ m)
    simp only [m,true_and,ne,false_and,or_false]
  refine ⟨X,H,?_,(e ..).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro b Y v
  have u : M.sub b a ∧ (∀ x, M.mem x Y ↔
      ∃ i Z, M.mem i b ∧ level M p i Z ∧ produced M p Z x) := by
    rcases (e ..).mp v with d|⟨rfl,rfl⟩
    · obtain ⟨m,k⟩ := (graph_iff h g _ _).mp d
      exact ⟨o.1 _ m,stage_unfold h (ZF.downward o m) k⟩
    · refine ⟨fun _ m => m,?_⟩
      intro x
      rw [z]
      constructor
      · exact fun ⟨i,Z,m,y,r⟩ => ⟨i,Z,m,((graph_iff h g ..).mp y).2,r⟩
      · exact fun ⟨i,Z,m,y,r⟩ => ⟨i,Z,m,(graph_iff h g ..).mpr ⟨m,y⟩,r⟩
  constructor
  · intro i m
    obtain ⟨Z,y⟩ := ih i (u.1 i m)
    exact ⟨_,(cut i (u.1 i m) _).mpr y⟩
  · intro t
    rw [u.2]
    constructor
    · exact fun ⟨i,Z,m,y,r⟩ => ⟨i,Z,m,(cut i (u.1 i m) _).mpr y,r⟩
    · exact fun ⟨i,Z,m,y,r⟩ => ⟨i,Z,m,(cut i (u.1 i m) _).mp y,r⟩
end Brief824.Relative
