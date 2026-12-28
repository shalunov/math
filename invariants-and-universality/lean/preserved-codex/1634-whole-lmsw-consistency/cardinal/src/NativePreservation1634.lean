import NativeGraphCover1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj small_of_equinum)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o a p A B k L : V.obj}

theorem onto_ground (c : Coded V P) (g : Generic P G) (h : o ∈ G) (cc : Chain P k)
    (inf : V.InfiniteCard L) (le : V.AtMost k L) (bd : V.AtMost A L)
    {f : g.Domain} (m : (carrier c g o).Map f (inc g o A) (inc g o B))
    (u : (carrier c g o).Onto f (inc g o A) (inc g o B)) : V.AtMost B L := by
  obtain ⟨r,s,b⟩ := graph_cover c g h cc m
  apply cover_bound (r:=r) inf bd
  · intro y hy
    obtain ⟨x,hx,e⟩ := u (inc g o y) ((inc_mem c g h _ _).mpr hy)
    obtain ⟨x,mx,rfl⟩ := (inc_members g h _ _).mp hx
    exact ⟨x,mx,s _ _ mx hy (e ▸ (m.2 _ hx).2)⟩
  · exact fun x hx C k => IU16410.ZFCModel.trans (b x hx C k) le

theorem noncollapse (c : Coded V P) (g : Generic P G) (h : o ∈ G) (cc : Chain P k)
    (inf : V.InfiniteCard k) (ord : V.Card B) (lt : V.mem k B)
    (small : V.mem A B) (f : g.Domain) (m : (carrier c g o).Map f (inc g o A) (inc g o B))
    (u : (carrier c g o).Onto f (inc g o A) (inc g o B)) : False := by
  obtain ⟨L,t,l,bd⟩ := below_cardinal ord (A:=A) (smaller ord small)
  rcases ord_compare inf.1.1 t.1 with sub|w
  · exact smaller ord lt (onto_ground c g h cc inf (V.refl_bound k)
      (IU16410.ZFCModel.trans bd (sub_bound sub)) m u)
  have ik : V.InfiniteCard L := ⟨t,.inr (inf.2.elim (fun e => e ▸ w)
    (fun z => t.1.1 k w _ z))⟩
  exact smaller ord l (onto_ground c g h cc ik (sub_bound (t.1.1 _ w)) bd m u)

theorem chain_preserves (c : Coded V P) (g : Generic P G) (h : o ∈ G) (cc : Chain P k)
    (inf : V.InfiniteCard k) (ord : V.Card B) (lt : V.mem k B) :
    (carrier c g o).Card (inc g o B) := by
  refine ⟨inc_ordinal c g h _ _ _ _ ord.1,?_⟩
  intro x hx e
  obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
  obtain ⟨f,m,_,u⟩ := e
  exact noncollapse c g h cc inf ord lt hi f m u

theorem inc_ord_iff (c : Coded V P) (g : Generic P G) (h : o ∈ G) (a : V.obj) :
    (carrier c g o).Ordinal (inc g o a) ↔ V.Ordinal a := by
  refine ⟨?_,inc_ordinal c g h _ _ _ _⟩
  intro u
  have t {b} (w : (carrier c g o).isTrans (inc g o b)) : V.isTrans b :=
    fun i hi j hj => (inc_mem c g h _ _).mp
      (w (inc g o i) ((inc_mem c g h _ _).mpr hi) (inc g o j) ((inc_mem c g h _ _).mpr hj))
  refine ⟨t u.1,fun i m => t (u.2.1 (inc g o i) ((inc_mem c g h _ _).mpr m)),?_⟩
  intro i j hi hj
  rcases u.2.2 (inc g o i) (inc g o j) ((inc_mem c g h _ _).mpr hi) ((inc_mem c g h _ _).mpr hj) with e|m|m
  · exact .inl (inc_injective c g h e)
  · exact .inr (.inl ((inc_mem c g h _ _).mp m))
  · exact .inr (.inr ((inc_mem c g h _ _).mp m))

theorem inc_map (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    {f : V.obj} (m : V.Map f A B) :
    let E := carrier c g o
    E.Map (inc g o f) (inc g o A) (inc g o B) ∧
      ∀ i, V.mem i A → E.app (inc g o f) (inc g o i) = inc g o (V.app f i) := by
  let E := carrier c g o
  have l := (ordinary_laws c g h).toValOperations
  have graph : Weak.Graph E (inc g o A) (inc g o B) (inc g o f) := by
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp hz
      obtain ⟨i,hi,rfl⟩ := m.1 _ hx
      exact ⟨inc g o i,inc g o (V.app f i),(inc_mem c g h _ _).mpr hi,
        (inc_mem c g h _ _).mpr (m.2 _ hi).1,inc_ordered c g h _ _⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
      refine ⟨inc g o (V.app f i),(inc_entry c g h _ _ _).mpr (m.2 _ hi).2,?_⟩
      intro y t
      obtain ⟨u,hu,w⟩ := (inc_members g h f _).mp t
      obtain ⟨j,_,rfl⟩ := m.1 _ hu
      obtain ⟨e,z⟩ := l.ordered_injective ((inc_ordered c g h _ _).symm.trans w)
      have ij := inc_injective c g h e
      subst i
      exact z.symm
  exact ⟨graph.toMap l,fun _ u => graph.app_eq l ((inc_entry c g h _ _ _).mpr (m.2 _ u).2)⟩

theorem inc_equi (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (u : V.Equinum A B) : (carrier c g o).Equinum (inc g o A) (inc g o B) := by
  obtain ⟨f,m,j,r⟩ := u
  obtain ⟨l,e⟩ := inc_map c g h m
  refine ⟨_,l,?_,?_⟩
  · intro x y hx hy eq
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    obtain ⟨t,ht,rfl⟩ := (inc_members g h _ _).mp hy
    exact congrArg (inc g o) (j _ _ hi ht
      (inc_injective c g h ((e _ hi).symm.trans (eq.trans (e _ ht)))))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    obtain ⟨t,ht,rfl⟩ := r i hi
    exact ⟨inc g o t,(inc_mem c g h _ _).mpr ht,e _ ht⟩

theorem card_reflect (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (e : (carrier c g o).Card (inc g o A)) : V.Card A :=
  ⟨(inc_ord_iff c g h _).mp e.1,fun i ht m =>
    e.2 (inc g o i) ((inc_mem c g h _ _).mpr ht) (inc_equi c g h m)⟩

end IU1634.Native
