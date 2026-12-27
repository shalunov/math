import DegreeRanks824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- The index is the model's own omega. All event codes occur in a single
set-sized function of the model, without requiring any external enumeration. -/
def events (M : Sets.{u}) (A : M.obj) :=
  (∃ D, M.Map A M.omega D) ∧ ∀ i, nat M i → code M (M.app A i)

def group (R : O M → Wire M) : Wire M := fun i k =>
  ∃ a b d, i = pair h a b ∧ k = pair h a d ∧ R a b d

theorem group_pair (R : O M → Wire M) (a b i k : O M) :
    group h R (pair h a i) (pair h b k) ↔ a = b ∧ R a i k := by
  constructor
  · rintro ⟨c,s,t,u,v,w⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp u
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp v
    exact ⟨rfl,w⟩
  · rintro ⟨rfl,w⟩
    exact ⟨_,_,_,rfl,rfl,w⟩

theorem any_group (R : O M → Wire M) (v : O M → Prop) (a i : O M) :
    any (group h R) v (pair h a i) ↔ any (R a) (fun k => v (pair h a k)) i := by
  constructor
  · rintro ⟨_,⟨m,n,l,t,rfl,p⟩,u⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp t
    exact ⟨_,p,u⟩
  · exact fun ⟨k,t,r⟩ => ⟨_,⟨a,i,k,rfl,rfl,t⟩,r⟩

theorem group_wf {R : O M → Wire M} (w : ∀ a, WF M (R a)) : WF M (group h R) := by
  intro S sub ne
  obtain ⟨x,m⟩ := h.inhabited_of_ne ne
  obtain ⟨a,i,u⟩ := decompose h ⟨x,sub x m⟩
  have g : Holds M S (pair h a i) := u ▸ (show Holds M S ⟨x,sub x m⟩ from m)
  obtain ⟨T,t,q⟩ := sectionIn h a S
  obtain ⟨k,v,n⟩ := w a T t (h.ne_empty ((q i).mpr g))
  refine ⟨_,(q k).mp v,?_⟩
  rintro _ z ⟨b,l,d,e,rfl,p⟩
  obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
  exact n _ ((q _).mpr z) p

def bitGraph (A : M.obj) (a : O M) : Wire M := fun i k =>
  edge M (M.app A a.val) i.val k.val

variable {A : M.obj}
theorem internal_graph (es : events M A) : RelIn M (group h (bitGraph A)) := by
  obtain ⟨⟨D,m⟩,e⟩ := es
  let s := push M.omega (push M.one fun _ => A)
  let f := someQ (someQ (someQ (both (Syntax.index 6 2 1 4)
    (both (Syntax.index 6 2 0 3)
      (someQ (both (cell 9 3 0) (someQ (both (Syntax.index 8 3 2 0) (cell 1 0 9)))))))))
  refine rel_by h _ f s ?_
  intro i k _
  simp only [f,s,some_ok,both_ok,cell_ok _ h,push]
  constructor
  · rintro ⟨a,b,d,x,y,p,t,l,u,v⟩
    rw [index_ok h _ _ _ _ _ rfl] at x y u
    let c : O M := ⟨a,x.1⟩
    let j : O M := ⟨b,x.2.1⟩
    let n : O M := ⟨d,y.2.1⟩
    have ep := (h.fmap m t).2
    subst p
    exact ⟨c,j,n,Subtype.ext (Address.index_unique h x (Indexed.index h c j)),
      Subtype.ext (Address.index_unique h y (Indexed.index h c n)),
      l,u,(h.fmap (e a x.1).1 v).2⟩
  · rintro ⟨a,b,d,rfl,rfl,l,u,v⟩
    refine ⟨a.val,b.val,d.val,?_,?_,_,(m.2 _ a.property).2,l,?_,?_⟩
    · rw [index_ok h _ _ _ _ _ rfl]
      exact Indexed.index h a b
    · rw [index_ok h _ _ _ _ _ rfl]
      exact Indexed.index h a d
    · rw [index_ok h _ _ _ _ _ rfl]
      exact u
    · exact (h.cell_app (e _ a.property).1 u.2.2.1 _).mpr v
end Brief824.Degree
