import NullHullChoice824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5300
open IU16410 IU8111DC.Packed
namespace Brief824.Degree
open Relative Indexed Run
universe u
variable {M : Sets.{u}}

/-- A null analytic projection is contained in one coded null event.
The event is the intersection of an internal sequence of open covers. -/
theorem null_hull (h : ZF M) (z : choice M) {q : M.obj} (cq : code M q)
    (n : coinNull M (fun r => ∃ x, real M x ∧ I M q x r)) :
    ∃ d, code M d ∧ coinNull M (event M d) ∧
      ∀ r x, real M r → real M x → I M q x r → event M d r := by
  obtain ⟨F,Y,m,f⟩ := Hull.cover_rows (M:=modelOf h) h z cq n
  obtain ⟨p,c,e⟩ := open_family_code h m
  obtain ⟨d,b,t⟩ := export_code h (every h (given h c) (all_rel h))
  have u (r) (rr : real M r) :
      event M d r ↔ ∀ i, nat M i → openCover M (M.app F i) r := by
    refine (t ⟨M,same h,r,r,rr,rr⟩ (zero h)).trans ?_
    exact ⟨fun v i ni => (e _ _ rr ni).mp (v ⟨i,ni⟩ trivial),
      fun v i _ => (e _ _ rr i.property).mpr (v _ i.property)⟩
  refine ⟨d,b,?_,?_⟩
  · intro i ni
    exact ⟨_,(f i ni).1,fun r rr v => (u r rr).mp v i ni⟩
  · intro r x rr rx v
    exact (u _ rr).mpr (fun i ni => (f i ni).2 _ _ rr rx v)

end Brief824.Degree
