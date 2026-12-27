import LevelSubsets824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def limit (M : Sets.{u}) (a : M.obj) := M.Ordinal a ∧ a ≠ M.empty ∧
  ∀ i, M.mem i a → M.mem (M.succ i) a
def continuous (M : Sets.{u}) (p G : M.obj) :=
  (∀ X, M.atPair G M.empty X → X = M.empty) ∧
  (∀ i X Y, M.atPair G i X → M.atPair G (M.succ i) Y → defP M p X Y) ∧
  (∀ i X, limit M i → M.atPair G i X →
    ∀ t, M.mem t X ↔ ∃ j Y, M.mem j i ∧ M.atPair G j Y ∧ M.mem t Y)

variable {a b X Y p : M.obj}
include h
theorem monotone (oa : M.Ordinal a) (ob : M.Ordinal b) (e : M.sub a b)
    (l : level M p a X) (r : level M p b Y) : M.sub X Y := by
  intro x u
  obtain ⟨i,Z,m,t,j⟩ := (stage_unfold h oa l _).mp u
  exact (stage_unfold h ob r _).mpr ⟨_,_,e _ m,t,j⟩

theorem transitive (oa : M.Ordinal a) (l : level M p a X) : M.isTrans X := by
  intro x u
  obtain ⟨i,Z,m,t,j⟩ := (stage_unfold h oa l _).mp u
  exact fun y w => monotone h (ZF.downward oa m) oa (oa.1 _ m) t l y (produced_sub j y w)

theorem first (l : level M p M.empty X) : X = M.empty := by
  apply h.ext
  intro t
  have o := ZF.downward h.omega_ord h.zero_nat
  rw [stage_unfold h o l]
  exact iff_of_false (fun ⟨i,_,m,_⟩ => h.empty_spec i m) (h.empty_spec _)

theorem next (oa : M.Ordinal a) (l : level M p a X) (r : level M p (M.succ a) Y) :
    defP M p X Y := by
  intro t
  rw [stage_unfold h (h.succ_ord oa) r]
  constructor
  · rintro ⟨i,Z,m,u,e⟩
    rcases (h.succ_iff ..).mp m with rfl|d
    · obtain rfl := level_unique h p _ oa Z X u l
      exact e
    · exact old h p (transitive h oa l) ((stage_unfold h oa l _).mpr ⟨_,_,d,u,e⟩)
  · exact fun e => ⟨_,_,(h.succ_iff ..).mpr (.inl rfl),l,e⟩

theorem at_limit (o : limit M a) (l : level M p a X) (t : M.obj) :
    M.mem t X ↔ ∃ i Y, M.mem i a ∧ level M p i Y ∧ M.mem t Y := by
  constructor
  · intro m
    obtain ⟨i,Z,u,v,e⟩ := (stage_unfold h o.1 l _).mp m
    have oi := ZF.downward o.1 u
    obtain ⟨Y,y⟩ := level_exists h p _ (h.succ_ord oi)
    exact ⟨_,_,o.2.2 i u,y,(next h oi v y t).mpr e⟩
  · exact fun ⟨i,Y,u,v,m⟩ => monotone h (ZF.downward o.1 u) o.1 (o.1.1 i u) v l t m

theorem tower (p : M.obj) (oa : M.Ordinal a) :
    ∃ G, graph M p a G ∧ continuous M p G ∧ (∀ i, M.mem i a → ∃ X, M.atPair G i X) ∧
      (∀ i X Y, M.atPair G i X → M.atPair G i Y → X = Y) ∧
      ∀ i X, M.atPair G i X → M.isTrans X := by
  obtain ⟨G,g⟩ := collect h p oa (fun _ m => level_exists h p _ (ZF.downward oa m))
  have t := graph_iff h g
  refine ⟨G,g,⟨fun _ u => first h ((t ..).mp u).2,?_,?_⟩,?_,?_,?_⟩
  · intro i X Y x y
    obtain ⟨m,l⟩ := (t ..).mp x
    exact next h (ZF.downward oa m) l ((t ..).mp y).2
  · intro i X o x b
    obtain ⟨m,l⟩ := (t ..).mp x
    rw [at_limit h o l]
    constructor
    · exact fun ⟨j,Y,u,v,e⟩ => ⟨_,_,u,(t ..).mpr ⟨oa.1 _ m _ u,v⟩,e⟩
    · exact fun ⟨j,Y,u,v,e⟩ => ⟨_,_,u,((t ..).mp v).2,e⟩
  · intro i m
    obtain ⟨X,r⟩ := level_exists h p _ (ZF.downward oa m)
    exact ⟨_,(t ..).mpr ⟨m,r⟩⟩
  · intro i X Y x y
    obtain ⟨m,l⟩ := (t ..).mp x
    exact level_unique h p _ (ZF.downward oa m) _ _ l ((t ..).mp y).2
  · intro i X x
    obtain ⟨m,l⟩ := (t ..).mp x
    exact transitive h (ZF.downward oa m) l
end Brief824.Relative
