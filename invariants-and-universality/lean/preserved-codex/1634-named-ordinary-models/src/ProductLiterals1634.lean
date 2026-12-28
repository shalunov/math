import ProductMerge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {a X Y D i x e z m : ZFSet.{u}}

def Cells (X : ZFSet.{u}) := prod digits (prod X digits)
def atom (i x y : ZFSet.{u}) := pair i (pair x y)
def Mark (p q i x y : ZFSet.{u}) :=
  (i = ∅ ∧ pair x y ∈ p) ∨ (i = one ∧ pair x y ∈ q)
def Literal (M m r z : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ q ∈ M, r = pair p q ∧ ∃ i ∈ M, ∃ x ∈ M, ∃ y ∈ M, ∃ e ∈ M,
    z = pair i e ∧ e = pair x y ∧ ∃ d ∈ M, Mark p q i x d ∧
      ((m = ∅ ∧ d = y) ∨ (m = one ∧ ¬ d = y))

theorem mark_single {p q A C d} (f : IsFunc A digits p) (g : IsFunc C digits q)
    (w : Mark p q i x d) (u : Mark p q i x e) : d = e := by
  rcases w with ⟨rfl,a⟩|⟨rfl,a⟩ <;> rcases u with ⟨h,b⟩|⟨h,b⟩
  · exact func_single f a b
  · exact (zero_ne_one h).elim
  · exact (zero_ne_one h.symm).elim
  exact func_single g a b

theorem literal_read {p q} (h : Literal M m (pair p q) (atom i x e)) :
    ∃ d ∈ M, Mark p q i x d ∧ ((m = ∅ ∧ d = e) ∨ (m = one ∧ ¬ d = e)) := by
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,_,_,t,k,h⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp v
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp k
  exact h

include B J in
theorem literal_put (p : P.Conditions) (q : Q.Conditions)
    (hi : i ∈ digits) (hx : x ∈ M) (he : e ∈ digits)
    {d} (hd : d ∈ digits) (l : Mark p.val q.val i x d)
    (k : (m = ∅ ∧ d = e) ∨ (m = one ∧ ¬ d = e)) :
    Literal M m (J.pack p q).val (atom i x e) :=
  ⟨_,P.down P.carrier_mem p.property,_,Q.down Q.carrier_mem q.property,rfl,
    _,B.transitive B.bits hi,_,hx,_,B.transitive B.bits he,
    _,B.space.pairing hx (B.transitive B.bits he),rfl,rfl,_,B.transitive B.bits hd,l,k⟩

include B in
theorem literal_mem (hd : D ∈ M) (hx : X ∈ M) (hm : m ∈ M) :
    relation D (Cells X) (Literal M m) ∈ M := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  apply B.rel hd (B.space.prod B.bits (B.space.prod hx B.bits))
  unfold Literal Mark
  internal_def

include B in
theorem Ranked.cells (h : Ranked M X) : Ranked M (Cells X) := by
  have w := B.omega_square.rank B.bits (B.omega_square.digits_le B)
  exact Ranked.mul B w (Ranked.mul B h w)

include B J in
theorem literal_small (v : StepBound M omega a) (h : IsCohen M X a P)
    (w : IsCohen M Y omega Q) (s : D ⊆ R.carrier) (m) :
    NumberedRows M D (Cells (X ∪ Y)) (relation D (Cells (X ∪ Y)) (Literal M m)) := by
  intro r t
  obtain ⟨p,q,e⟩ := J.unpack ⟨r,s t⟩
  have eq : r = pair p.val q.val := congrArg Subtype.val e
  obtain ⟨A,am,ax,ak,f⟩ := prep_size B v h p
  obtain ⟨_,C,cm,cy,ck,g⟩ := (w.cond _).mp q.property
  have d := B.omega_square
  have u := d.sum B am cm ak (B.finite_bound cm (finite_domain ck))
  have k := d.digits_le B
  have b := B.space.union am cm
  have y := d.mul B b B.bits u k
  have z := B.space.prod b B.bits
  refine ⟨Cells (A ∪ C),B.space.prod B.bits z,?_,d.mul B B.bits z k y,?_⟩
  · intro i a
    obtain ⟨j,l,x,m,rfl⟩ := mem_prod.mp a
    obtain ⟨x,i,t,n,rfl⟩ := mem_prod.mp m
    exact pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨(mem_union.mp i).elim
      (fun p => mem_union.mpr (.inl (ax p))) (fun p => mem_union.mpr (.inr (cy p))),n⟩⟩
  intro i a c
  obtain ⟨j,l,x,m,rfl⟩ := mem_prod.mp a
  obtain ⟨x,_,t,n,rfl⟩ := mem_prod.mp m
  have z := (rel_mem.mp c).2.2
  rw [eq] at z
  obtain ⟨_,_,b,_⟩ := literal_read z
  refine pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨mem_union.mpr ?_,n⟩⟩
  exact b.elim (fun v => .inl (pair_mem_prod.mp (f.1 v.2)).1)
    (fun v => .inr (pair_mem_prod.mp (g.1 v.2)).1)

end IU1634.Internal
