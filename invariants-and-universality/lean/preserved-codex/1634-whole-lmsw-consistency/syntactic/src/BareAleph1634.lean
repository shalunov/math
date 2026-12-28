import BareEnumeration1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
namespace IU1634.Bare
open IU16410 (Sets push)
open IU16410.CohenRealization.Weak
open IU1634.Syntax (OrdinaryZFC)
variable {M : Sets.{0}} (h : OrdinaryZFC M) {a b i j k f : M.obj}

def Ready (M : Sets.{0}) (i : M.obj) := ∃! k, At M M.omega i k
include h

theorem at_unique (o : M.Ordinal i) (s : ∀ j, M.mem j i → Ready M j)
    (u : At M M.omega i a) (v : At M M.omega i b) : a = b := by
  have apart {x y} (p : At M M.omega i x) (q : At M M.omega i y) (e : M.mem x y) : False := by
    obtain ⟨j,hj,r⟩ := index_of h q o e (aleph_of h p).1
    obtain ⟨z,zx,t⟩ := smaller_at h p o hj
    exact not_self h.toFragment x ((s _ hj).unique t r ▸ zx)
  rcases weak_compare_ord h.toFragment (aleph_of h u).1.1.1 (aleph_of h v).1.1.1 with e|e|e
  · exact e
  · exact (apart u v e).elim
  · exact (apart v u e).elim

theorem at_step (o : M.Ordinal i) (s : ∀ j, M.mem j i → Ready M j) : Ready M i := by
  obtain ⟨p,d⟩ := atD h 2 1 0
  let e := env M.omega
  have read (x y) : p.holds M.mem (push y (push x e)) ↔ At M M.omega x y := d _
  obtain ⟨S,w⟩ := h.replacement p e i (by
    intro x hx
    obtain ⟨y,m,u⟩ := s _ hx
    exact ⟨y,(read _ _).mpr m,fun _ r => u _ ((read _ _).mp r)⟩)
  have elem (y) : M.mem y S ↔ ∃ x, M.mem x i ∧ At M M.omega x y :=
    (w _).trans (exists_congr fun x => and_congr_right fun _ => read x y)
  obtain ⟨c,inf,up,min⟩ := least_upper h S (by
    intro a ha
    obtain ⟨_,_,t⟩ := (elem _).mp ha
    exact (aleph_of h t).1.1.1)
  let R : Relation M := fun v x y => At M (v 0) x y
  have code : Coded M R := fun ι x y => atD h (ι 0) x y
  obtain ⟨F,g,r⟩ := functional_graph h.toFragment i c code e s
    (fun x y hx z => up y ((elem _).mpr ⟨x,hx,z⟩))
  have eq {x y} (m : M.atPair F x y) : At M M.omega x y :=
    (r x (g.fields h.toValOperations m).1 y).mp m
  have lt {x y u v} (p : M.atPair F x u) (q : M.atPair F y v) (m : M.mem x y) :
      M.mem u v := by
    have hxi := (g.fields h.toValOperations p).1
    have hyi := (g.fields h.toValOperations q).1
    obtain ⟨z,hz,t⟩ := smaller_at h (eq q) (ord_down o hyi) m
    exact (s _ hxi).unique t (eq p) ▸ hz
  have lower (t) (tc : M.mem t c) (l : M.InfiniteCard t) : M.mem t S := by
    by_contra miss
    apply min _ tc l
    intro u hu
    obtain ⟨x,hx,z⟩ := (elem u).mp hu
    rcases weak_compare_ord h.toFragment (aleph_of h z).1.1.1 l.1.1 with same|m|m
    · exact (miss (same ▸ hu)).elim
    · exact m
    obtain ⟨j,hj,atj⟩ := index_of h z (ord_down o hx) m l
    exact (miss ((elem _).mpr ⟨j,o.1 _ hx _ hj,atj⟩)).elim
  have full : At M M.omega i c := by
    refine ⟨F,inf,g,?_,?_⟩
    · intro x y u v p q
      constructor
      · exact lt p q
      · intro m
        rcases o.2.2 _ _ (g.fields h.toValOperations p).1 (g.fields h.toValOperations q).1 with a|a|a
        · subst y
          have same := (g.2 _ (g.fields h.toValOperations p).1).unique p q
          exact (not_self h.toFragment _ (same ▸ m)).elim
        · exact a
        · have ord := (aleph_of h (eq q)).1.1.1
          exact (not_self h.toFragment _ (ord.1 _ m _ (lt q p a))).elim
    · intro t
      constructor
      · rintro ⟨tc,l⟩
        obtain ⟨x,hx,m⟩ := (elem _).mp (lower _ tc l)
        exact ⟨x,(r _ hx _).mpr m⟩
      · rintro ⟨x,q⟩
        exact ⟨(g.fields h.toValOperations q).2,(aleph_of h (eq q)).1⟩
  exact ⟨c,full,fun _ m => at_unique h o s m full⟩

theorem at_exists (o : M.Ordinal i) : Ready M i := by
  have d : D M (fun s => ¬∃ y, At M (s 1) (s 0) y ∧ ∀ z, At M (s 1) (s 0) z → z = y) := by
    apply D.neg
    apply D.some
    apply D.both (atD h 2 1 0)
    apply D.every
    exact (atD h 3 2 0).imp (D.equal _ 0 1)
  obtain ⟨S,s⟩ := cut h.toFragment (M.succ i) (env M.omega) _ d
  have bad (x) : M.mem x S ↔ M.mem x (M.succ i) ∧ ¬ Ready M x := s x
  by_contra m
  obtain ⟨x,hx,min⟩ := h.foundation S (nonempty_ne h.toFragment
    ((bad i).mpr ⟨(weak_mem_succ h.toFragment _ _).mpr (.inr rfl),m⟩))
  obtain ⟨u,n⟩ := (bad x).mp hx
  apply n
  apply at_step h (ord_down (ord_succ h o) u)
  intro j hj
  by_contra z
  exact min j hj ((bad _).mpr ⟨(ord_succ h o).1 _ u _ hj,z⟩)

theorem aleph_exists (o : M.Ordinal i) : ∃ k, M.IsAleph i k := by
  obtain ⟨k,w,_⟩ := at_exists h o
  exact ⟨k,aleph_of h w⟩

end IU1634.Bare
