module
public import SKColdCurrentClosedMesh

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E V : Type}

/-- Every step in a chosen path came from the exact earlier positive test
whose exposed endpoint route is precisely the prefix preceding this step.
In particular, that earlier test had the same integer lift as path lifting. -/
def RouteExplained (src dst : E → V) (records : List (TestLog E V)) (es : List E) : Prop :=
  ∀ (i : ℕ) (hi : i<es.length), ∃ q∈records,
    q.2.1=es[i] ∧ 0<q.2.2 ∧ q.1.route (sourceEnd src dst q.1 q.2.1)=es.take i

theorem RouteExplained.mono {src dst : E → V} {records records' : List (TestLog E V)}
    {es : List E} (h : RouteExplained src dst records es)
    (hh : ∀ q∈records, q∈records') : RouteExplained src dst records' es := by
  intro i hi
  obtain ⟨q,hq,he,hk,ht⟩ := h i hi
  exact ⟨q,hh q hq,he,hk,ht⟩

theorem RouteExplained.extend {src dst : E → V} {records : List (TestLog E V)}
    {es : List E} (h : RouteExplained src dst records es) (q : TestLog E V)
    (hk : 0<q.2.2) (hp : q.1.route (sourceEnd src dst q.1 q.2.1)=es) :
    RouteExplained src dst (records++[q]) (es++[q.2.1]) := by
  intro i hi
  by_cases h0 : i<es.length
  · obtain ⟨w,hw,he,hh,ht⟩ := h i h0
    exact ⟨w,List.mem_append_left _ hw,
      by rw [List.getElem_append_left h0];exact he,
      hh,by rw [List.take_append_of_le_length h0.le];exact ht⟩
  · have h1 : i=es.length := by simp only [List.length_append,List.length_singleton] at hi;omega
    subst i
    refine ⟨q,List.mem_append_right _ List.mem_cons_self,?_,hk,?_⟩
    · simp
    · simpa using hp

def StateOrigins (src dst : E → V) (records : List (TestLog E V)) (s : TraceState E V) : Prop :=
  ∀ v∈s.base.reached, RouteExplained src dst records (s.route v)

theorem commit_origins {src dst : E → V} {records : List (TestLog E V)}
    {s : TraceState E V} {e : E} (hcut : crosses s.base.reached (src e) (dst e))
    (hs : StateOrigins src dst records s) (k : ℕ) :
    StateOrigins src dst (records++[(s,e,k)]) (commit src dst s e k) := by
  intro v hv
  by_cases hk : k=0
  · have hv' : v∈s.base.reached := by simpa [commit,test,hk] using hv
    simpa [commit,hk] using
      (hs v hv').mono (fun w hw => List.mem_append_left [(s,e,k)] hw)
  · obtain ⟨hNear,hFar,hdir⟩ := cut_orientation hcut
    by_cases hv' : v=newEnd src dst s e
    · simpa [commit,hk,hv'] using
        (hs _ hNear).extend (s,e,k) (Nat.pos_of_ne_zero hk) rfl
    · have hb : v=src e ∨ v=dst e ∨ v∈s.base.reached := by
        simpa [commit,test,hk] using hv
      have ho : v∈s.base.reached := by
        rcases hb with he|he|he
        · rcases hdir with hh|hh
          · rw [he,hh.1]; exact hNear
          · exact False.elim (hv' (he.trans hh.2))
        · rcases hdir with hh|hh
          · exact False.elim (hv' (he.trans hh.2))
          · rw [he,hh.1]; exact hNear
        · exact he
      simpa [commit,hk,hv'] using
        (hs v ho).mono (fun w hw => List.mem_append_left [(s,e,k)] hw)

theorem logged_route_origins {src dst : E → V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) {s : TraceState E V} {records : List (TestLog E V)}
    (hs : StateOrigins src dst records s) :
    StateOrigins src dst (records++(logged src dst score fuel s).2)
      (logged src dst score fuel s).1 := by
  induction fuel generalizing s records with
  | zero => simpa [logged] using hs
  | succ fuel ih =>
    rw [logged]
    split
    · next hn =>
      dsimp only
      have hi := ih (commit_origins (Finset.mem_filter.mp hn.choose_spec).2 hs (score s hn.choose))
      simpa only [List.append_assoc,List.singleton_append] using hi
    · simpa using hs

theorem logged_initial_route_origins [Fintype E] (src dst : E → V) (score : TraceState E V → E → ℕ)
    (fuel : ℕ) (a : V) :
    let s : TraceState E V := ⟨⟨{a},univ⟩,fun _ => []⟩
    StateOrigins src dst (logged src dst score fuel s).2 (logged src dst score fuel s).1 := by
  classical
  let s : TraceState E V := ⟨⟨{a},univ⟩,fun _ => []⟩
  have hi : StateOrigins src dst [] s := by
    intro v h i hi
    change i<0 at hi
    omega
  simpa only [List.nil_append] using logged_route_origins (score := score) fuel hi

end SKCold.Current
end

#print axioms SKCold.Current.logged_initial_route_origins
