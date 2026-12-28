import FrontRelation1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {I R : ZFSet.{u}}

include B in
theorem walk_below (h : Ranked M P.carrier) (p : P.Conditions) (rm : R ∈ M)
    (k : ∀ n ∈ omega, ∀ q : P.Conditions, P.le q p →
      ∃ t : P.Conditions, P.le t q ∧ pair (pair n q.val) t.val ∈ R) :
    ∃ Z ∈ M, ∃ s : Descent P Z, s.term 0 = p ∧
      ∀ n, pair (pair (number n) (s.term n).val) (s.term (n+1)).val ∈ R := by
  have pm := P.down P.carrier_mem p.property
  have po := P.order_mem
  have cm := B.space.prod B.nat h.1
  let L := relation (prod omega P.carrier) P.carrier (fun z y =>
    ∃ n ∈ M, ∃ q ∈ M, z = pair n q ∧ pair y q ∈ P.orderCode ∧
      (pair q p.val ∈ P.orderCode → pair z y ∈ R))
  have lm : L ∈ M := B.rel cm h.1 (by internal_def)
  obtain ⟨F,fm,f,a⟩ := Ranked.pick B h cm lm (by
    intro z w
    obtain ⟨n,i,q,j,rfl⟩ := mem_prod.mp w
    have nm := B.transitive B.nat i
    have qm := B.transitive h.1 j
    by_cases l : P.le ⟨q,j⟩ p
    · obtain ⟨t,v,d⟩ := k n i _ l
      exact ⟨_,t.property,rel_mem.mpr ⟨w,t.property,n,nm,q,qm,rfl,v,fun _ => d⟩⟩
    exact ⟨_,j,rel_mem.mpr ⟨w,j,n,nm,q,qm,rfl,P.refl ⟨_,j⟩,fun o => (l o).elim⟩⟩)
  obtain ⟨Z,m,t,eq,g⟩ := B.iterate h.1 fm p.property f
  have l {n x y} (i : n ∈ omega) (u : pair n x ∈ Z) (v : pair (insert n n) y ∈ Z) :
      pair y x ∈ P.orderCode ∧ (pair x p.val ∈ P.orderCode → pair (pair n x) y ∈ R) := by
    obtain ⟨_,_,_,_,_,_,e,w⟩ := rel_mem.mp (a (g n i _ _ u v))
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact w
  have s : Descent P Z := ⟨t,fun _ i _ _ u v => (l i u v).1⟩
  have start : s.term 0 = p := Subtype.ext (func_single t (s.at_term 0) eq)
  refine ⟨Z,m,s,start,?_⟩
  intro n
  have e : P.le (s.term n) p := start ▸ s.le (Nat.zero_le n)
  exact (l (number_mem n) (s.at_term n) (s.at_term (n+1))).2 e

include B in
theorem ClosedIn.fill (h : ClosedIn P) (p : P.Conditions) (k : AtMost M omega I) (rm : R ∈ M)
    (d : ∀ i ∈ I, ∀ q : P.Conditions, P.le q p → ∃ t : P.Conditions, P.le t q ∧ pair i t.val ∈ R)
    (u : ∀ i ∈ I, ∀ q t : P.Conditions, P.le t q → pair i q.val ∈ R → pair i t.val ∈ R) :
    ∃ q : P.Conditions, P.le q p ∧ ∀ i ∈ I, pair i q.val ∈ R := by
  obtain ⟨im,D,m,f⟩ := k
  let L := relation (prod omega P.carrier) P.carrier (fun z y =>
    ∀ i ∈ M, i ∈ I → ∀ n ∈ M, Part M true z n → pair i n ∈ D → pair i y ∈ R)
  have lm : L ∈ M := by
    apply B.rel (B.space.prod B.nat h.rank.1) h.rank.1
    simp only [Part]
    internal_def
  obtain ⟨Z,zm,s,start,w⟩ := walk_below B h.rank p lm (by
    intro n j q l
    have g := pair_mem_prod.mpr ⟨j,q.property⟩
    by_cases o : ∃ i ∈ I, pair i n ∈ D
    · obtain ⟨i,a,v⟩ := o
      obtain ⟨t,b,r⟩ := d i a q l
      refine ⟨t,b,rel_mem.mpr ⟨g,t.property,?_⟩⟩
      rintro i' _ _ _ _ ⟨_,_,eq⟩ e
      obtain ⟨rfl,_⟩ := pair_inj.mp eq
      exact f.2 _ _ _ v e ▸ r
    refine ⟨q,P.refl q,rel_mem.mpr ⟨g,q.property,?_⟩⟩
    rintro i _ a _ _ ⟨_,_,eq⟩ e
    obtain ⟨rfl,_⟩ := pair_inj.mp eq
    exact (o ⟨i,a,e⟩).elim)
  obtain ⟨q,a⟩ := h.fusion Z zm s
  refine ⟨q,start ▸ a 0,?_⟩
  intro i j
  obtain ⟨x,t,_⟩ := f.1.2 _ j
  have b := (pair_mem_prod.mp (f.1.1 t)).2
  obtain ⟨n,rfl⟩ := numbered b
  exact u i j _ _ (a (n+1)) ((rel_mem.mp (w n)).2.2 _ (B.transitive im j) j _
    (B.transitive B.nat b) ⟨_,B.transitive h.rank.1 (s.term n).property,rfl⟩ t)

end IU1634.Internal
