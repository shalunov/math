module
public import SKColdCurrentExplore

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E V : Type}

inductive LabelWalk (src dst : E → V) (root : V) : List E → V → Prop
  | nil : LabelWalk src dst root [] root
  | snoc {xs : List E} {u v : V} (e : E) (path : LabelWalk src dst root xs u)
      (he : (src e=u ∧ dst e=v) ∨ (dst e=u ∧ src e=v)) :
      LabelWalk src dst root (xs++[e]) v

/-- Every reached quotient vertex has a stored route from the root. An actual
line representative is obtained by lifting that route from 0. -/
structure TraceState (E V : Type) where
  base : ExploreState E V
  route : V → List E

def sourceEnd (src dst : E → V) (s : TraceState E V) (e : E) : V :=
  if src e∈s.base.reached then src e else dst e

def newEnd (src dst : E → V) (s : TraceState E V) (e : E) : V :=
  if src e∈s.base.reached then dst e else src e

theorem cut_orientation {src dst : E → V} {s : TraceState E V} {e : E}
    (h : crosses s.base.reached (src e) (dst e)) :
    sourceEnd src dst s e∈s.base.reached ∧ newEnd src dst s e∉s.base.reached ∧
      ((src e=sourceEnd src dst s e ∧ dst e=newEnd src dst s e) ∨
        (dst e=sourceEnd src dst s e ∧ src e=newEnd src dst s e)) := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · simp [sourceEnd,newEnd,h1,h2]
  · simp [sourceEnd,newEnd,h1,h2]

def commit (src dst : E → V) (s : TraceState E V) (e : E) (q : ℕ) : TraceState E V :=
  ⟨test src dst (fun _ _ => q) s.base e,
    if q=0 then s.route else
      fun v => if v=newEnd src dst s e then
        s.route (sourceEnd src dst s e)++[e] else s.route v⟩

def liveRoutes (src dst : E → V) (root : V) (s : TraceState E V) : Prop :=
  ∀ v∈s.base.reached, LabelWalk src dst root (s.route v) v

theorem commit_route {src dst : E → V} {root : V} {s : TraceState E V} {e : E}
    (hp : crosses s.base.reached (src e) (dst e))
    (hs : liveRoutes src dst root s) (q : ℕ) :
    liveRoutes src dst root (commit src dst s e q) := by
  intro v hv
  by_cases hq : q=0
  · simpa [commit,hq] using hs v (by simpa [commit,test,hq] using hv)
  · obtain ⟨hear, hnew, horient⟩ := cut_orientation hp
    by_cases he : v=newEnd src dst s e
    · subst v
      simpa [commit,hq] using LabelWalk.snoc e (hs _ hear) horient
    · have hold : v∈s.base.reached := by
        have h : v=src e ∨ v=dst e ∨ v∈s.base.reached := by
          simpa [commit,test,hq] using hv
        rcases h with h|h|h
        · rcases horient with h₁|h₁
          · rw [h,h₁.1]; exact hear
          · exact False.elim (he (h.trans h₁.2))
        · rcases horient with h₁|h₁
          · exact False.elim (he (h.trans h₁.2))
          · rw [h,h₁.1]; exact hear
        · exact h
      simpa [commit,hq,he] using hs _ hold

abbrev TestLog (E V : Type) := TraceState E V × E × ℕ

/-- Record each test at the precise prior state that determines its lift. -/
def logged (src dst : E → V) (score : TraceState E V → E → ℕ) :
    ℕ → TraceState E V → TraceState E V × List (TestLog E V)
  | 0, s => (s,[])
  | fuel+1, s =>
    if h : (pending src dst s.base).Nonempty then
      let e := h.choose
      let q := score s e
      let o := logged src dst score fuel (commit src dst s e q)
      (o.1,(s,e,q)::o.2)
    else (s,[])

theorem logged_routes {src dst : E → V} {root : V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) {s : TraceState E V} (hs : liveRoutes src dst root s) :
    liveRoutes src dst root (logged src dst score fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    rw [logged]
    split
    · next h =>
      exact ih (commit_route (Finset.mem_filter.mp h.choose_spec).2 hs _)
    · exact hs

/-- Recoloring that preserves the queried sums at every recorded lifted edge
preserves the entire deterministic transcript without assumptions about any
untested sums. This is the exact replay property needed for involution. -/
theorem logged_congr_queries {src dst : E → V} {score other : TraceState E V → E → ℕ}
    (fuel : ℕ) (s : TraceState E V)
    (agree : ∀ w ∈ (logged src dst score fuel s).2, other w.1 w.2.1=w.2.2) :
    logged src dst other fuel s = logged src dst score fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [logged] at agree ⊢
    rw [logged]
    split at agree
    · next h =>
      rw [dif_pos h,dif_pos h]
      have he : other s h.choose = score s h.choose :=
        agree _ (List.mem_cons_self ..)
      dsimp only
      rw [he, ih _ (fun w hw => agree _ (List.mem_cons_of_mem _ hw))]
    · next h => rw [dif_neg h,dif_neg h]

end SKCold.Current
end

#print axioms SKCold.Current.commit_route
#print axioms SKCold.Current.logged_routes
#print axioms SKCold.Current.logged_congr_queries
