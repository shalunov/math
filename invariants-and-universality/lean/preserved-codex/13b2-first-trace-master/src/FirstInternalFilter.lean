import FirstInternalDense
/-! Filters over the countable transitive fragment are themselves coded
in V. Only dense subsets belonging to the fragment have to be met. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U X S H B f p q : V.obj}

structure FilterOver (V : ZFCModel.{0}) (U S H : V.obj) : Prop where
  sub : V.sub H S
  nonempty : ∃ p, V.mem p H
  weaker : ∀ p q, V.mem p H → V.mem q S → V.sub q p → V.mem q H
  directed : ∀ p q, V.mem p H → V.mem q H → ∃ r, V.mem r H ∧ V.sub p r ∧ V.sub q r
  meets : ∀ D, V.mem D U → DenseIn V S D → ∃ p, V.mem p H ∧ V.mem p D

def Generates (V : ZFCModel.{0}) (S H f : V.obj) :=
  ∀ q, V.mem q H ↔ V.mem q S ∧ Chosen V f q

theorem generated_set (V : ZFCModel.{0}) (S f : V.obj) (d : Desc V f)
    (s : V.sub S (pres V).carrier) : ∃ H, Generates V S H f := by
  obtain ⟨H,h⟩ := V.cut S (push V.omega (V.env f))
    (fun t => ∃ n r, V.mem n (t 1) ∧ V.atPair (t 2) n r ∧ V.sub (t 0) r) (by int16410)
  refine ⟨H,?_⟩
  intro q
  apply (h q).trans
  apply and_congr_right
  intro hq
  constructor
  · rintro ⟨n,r,hn,k,l⟩
    have eq : V.app f n = r := map_at d.1 k
    exact ⟨n,hn,((pres V).valid _).mp (d.1.2 _ hn).1,((pres V).valid _).mp (s _ hq),eq.symm ▸ l⟩
  · rintro ⟨n,hn,r⟩
    exact ⟨n,_,hn,(d.1.2 _ hn).2,r.2.2⟩

theorem row_in_filter (d : Desc V f) (m : V.Map f V.omega S) (h : Generates V S H f)
    (n) (hn : V.mem n V.omega) : V.mem (V.app f n) H :=
  (h _).mpr ⟨(m.2 _ hn).1,n,hn,IU11121.Forcing.self (((pres V).valid _).mp (d.1.2 _ hn).1)⟩

theorem walk_filter (h : Walk V S B p f) (s : V.sub S (pres V).carrier)
    (full : ∀ D, V.mem D U → DenseIn V S D → V.mem D B) :
    ∃ H, FilterOver V U S H ∧ V.mem p H ∧ Generates V S H f := by
  obtain ⟨H,e⟩ := generated_set V S f h.desc s
  have rows := row_in_filter h.desc h.rows e
  have start : V.mem p H := h.start ▸ rows _ V.laws.infinity.1.1
  refine ⟨H,⟨fun _ t => ((e _).mp t).1,⟨p,start⟩,?_,?_,?_⟩,start,e⟩
  · intro x y hx hy l
    obtain ⟨_,n,hn,k⟩ := (e _).mp hx
    exact (e _).mpr ⟨hy,n,hn,k.trans ⟨k.2.1,((pres V).valid _).mp (s _ hy),l⟩⟩
  · intro x y hx hy
    obtain ⟨_,i,hi,l⟩ := (e _).mp hx
    obtain ⟨_,j,hj,k⟩ := (e _).mp hy
    obtain ⟨n,hn,u,v⟩ := later_row h.desc hi hj
    exact ⟨_,rows n hn,fun _ t => u _ (l.2.2 _ t),fun _ t => v _ (k.2.2 _ t)⟩
  · intro D m d
    obtain ⟨n,hn,t⟩ := h.meets _ (full _ m d) d
    exact ⟨_,rows n hn,t⟩

theorem decided_cofinal (r : Roster V U X S) (g : FilterOver V U S H)
    (h : Generates V S H f) (hp : V.mem p S) (no : ¬ V.mem p H) : Omitted V f p := by
  obtain ⟨D,b,d,k⟩ := r.decision hp
  obtain ⟨q,hq,t⟩ := g.meets D b k
  have w := ((d _).mp t).2.resolve_left (fun l => no (g.weaker q p hq hp l))
  obtain ⟨_,n,hn,j⟩ := (h q).mp hq
  exact ⟨n,hn,w.lower_left j.2.2⟩

theorem resolved_filter (r : Roster V U X S) (g : FilterOver V U S H)
    (m : V.Map f V.omega S) (h : Generates V S H f) : Resolves V f S := by
  intro p hp
  obtain ⟨D,d⟩ := decider_set V (pres V).carrier p
  refine ⟨D,d,?_⟩
  by_cases k : V.mem p H
  · obtain ⟨_,n,hn,l⟩ := (h _).mp k
    exact ⟨n,hn,(d _).mpr ⟨r.sub _ (m.2 n hn).1,.inl l.2.2⟩⟩
  · obtain ⟨n,hn,w⟩ := decided_cofinal r g h hp k
    exact ⟨n,hn,(d _).mpr ⟨r.sub _ (m.2 n hn).1,.inr w⟩⟩

theorem covered_filter (r : Roster V U X S) (g : FilterOver V U S H)
    (h : Generates V S H f) : CoversRoster V f X := by
  intro x hx
  obtain ⟨D,d,z,b⟩ := r.hit_requirement hx
  obtain ⟨p,hp,t⟩ := g.meets D d b
  obtain ⟨y,j⟩ := ((z _).mp t).2
  obtain ⟨_,n,hn,l⟩ := (h _).mp hp
  obtain ⟨E,w,_⟩ := hit_dense (((r.points _).mp hx).2)
  exact ⟨E,w,n,hn,(w _).mpr ⟨((pres V).valid _).mpr l.1,y,l.2.2 _ j⟩⟩

end IU13B2.Dyadic.FirstTrace
