import IU13BODense

/-! Every small dense set of triples is predense below the single
strengthening obtained by changing only the assignment. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}

def CompatibleR (p q : R) := ∃ t : R, t.Ext p ∧ t.Ext q

def Master (M : Z) (S : Stock) (p : R) :=
  ∀ D ∈ M, D ⊆ carrier number S → S.Dense {q | code number q ∈ D} →
    ∀ r : R, r.Ext p → ∃ q ∈ S.pool, code number q ∈ D ∧ CompatibleR r q

theorem common_triple {r q : R} (e : r.a.Ext q.a)
    (c : Second.Compatible r.a.total r.b q.b) : CompatibleR r q := by
  obtain ⟨b,l,t⟩ := c
  let d : Second := ⟨b.s,r.b.H ∪ q.b.H⟩
  have ok : Dom r.a d := by
    intro x h
    exact (Finset.mem_union.mp h).elim (r.ok x) (fun u => stronger e (q.ok x u))
  have right : d.Ext r.a.total q.b := ⟨t.1,Finset.subset_union_right,t.2.2⟩
  exact ⟨⟨r.a,d,ok⟩,⟨fun _ _ h => h,l.1,Finset.subset_union_left,l.2.2⟩,
    e,right.change (fun _ h => Assignment.total_eq (e _ _ (q.data h)))⟩

theorem dense_encoded {S : Stock} {c : carrier number S ∈ M} {o : order number S ∈ M}
    (dense : S.Dense {q | code number q ∈ D}) (p : (poset number P c o).Conditions) :
    ∃ q : (poset number P c o).Conditions, (poset number P c o).le q p ∧ q.val ∈ D := by
  obtain ⟨_,h⟩ := p
  obtain ⟨r,rfl⟩ := mem_range.mp h
  obtain ⟨q,hq,w,v⟩ := dense r.val r.property
  exact ⟨⟨_,in_carrier number hq⟩,(order_iff number hq r.property).mpr w,v⟩

theorem master_of_filter (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M) (rep : Replaces M)
    (hg : Generic P K) {p : R} (sub : ∀ q ∈ K, q.val ⊆ graph p.a) :
    Master M (stock A B U V) p := by
  have H := decision_clauses (P := P) B sep
  obtain ⟨L,_,_,u,_⟩ := first_generic P A B U V hg
  intro D md sd dense r l
  obtain ⟨T,mt,st,h,d⟩ :=
    section_dense (hc := hc) (ho := ho) H sep hg u md sd (dense_encoded dense)
  obtain ⟨a,ka,w⟩ := dense_wide hc ho sep rep hg u mt st d
  have ext (q : P.Conditions) (k : q ∈ K) : q.val ⊆ graph r.a :=
    fun _ v => graph_ext.mpr l.1 (sub q k v)
  have ea : r.a.Ext a := graph_ext.mp (ext _ ka.choose_spec)
  obtain ⟨c,m,b⟩ := w r.a.total (fun _ _ e => Assignment.total_eq (ea _ _ e)) r.b
  obtain ⟨q,k,y⟩ := (h _).mp m
  obtain ⟨t,e⟩ := mem_range.mp (sd y)
  obtain ⟨f,j⟩ := pair_inj.mp e
  have u' : graph t.val.a = q.val := f
  have et : r.a.Ext t.val.a := graph_ext.mp (by rw [u']; exact ext _ k)
  rw [← snd_inj j] at b
  exact ⟨t.val,t.property,e.symm ▸ y,common_triple et b⟩

theorem master_through [Countable ↥M] (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M) (rep : Replaces M)
    (p : R) (hp : p ∈ (stock A B U V).pool) :
    ∃ q : R, q.Ext p ∧ q.b = p.b ∧ (∀ x, q.a.val x ≠ none ↔ tape x ∈ M) ∧
      Master M (stock A B U V) q ∧ ∃ K : Set P.Conditions, Generic P K ∧
        graph q.a = sUnion (filterSet P K) ∧
        ∀ b : Assignment, b.Ext q.a → ∀ t : P.Conditions, (t ∈ K ↔ t.val ⊆ graph b) := by
  let t : P.Conditions := ⟨graph p.a,hp⟩
  obtain ⟨K,a,hg,hk,eq,dom,f⟩ := first_master A B U V (cut_clauses (P := P) B sep) t
  have sub (z : P.Conditions) (k : z ∈ K) : z.val ⊆ graph a :=
    (f a (fun _ _ h => h) z).mp k
  have e := graph_ext.mp (show graph p.a ⊆ graph a from sub t hk)
  let q : R := ⟨a,p.b,fun _ h => stronger e (p.ok _ h)⟩
  exact ⟨q,⟨e,Second.ext_refl _ _⟩,rfl,dom,
    master_of_filter hc ho sep rep hg (p := q) sub,K,hg,eq,f⟩

end IU13B.Outer
