import RankedUnion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X Y : ZFSet.{u}} {P Q R : InternalForcing M}

include B in
theorem Square.sum (h : Square M a) (hx : X ∈ M) (hy : Y ∈ M)
    (u : Below M X a) (v : Below M Y a) : Below M (X ∪ Y) a :=
  B.compose (B.space.union hx hy) h.mem (B.sum_bound hx hy h.mem u v)
    (h.mul B B.bits h.mem (h.digits_le B) (B.idBound h.mem))

include B in
theorem prep_size (v : StepBound M omega a) (h : IsCohen M X a P) (p : P.Conditions) :
    ∃ D ∈ M, D ⊆ X ∧ Below M D omega ∧ IsFunc D digits p.val := by
  obtain ⟨_,D,d,s,⟨i,t,F,f,g⟩,m⟩ := (h.cond _).mp p.property
  exact ⟨_,d,s,B.compose d B.nat ⟨F,f,g⟩ (B.short v.next B.nat v.mem t),m⟩

include B in
theorem prep_merge (v : StepBound M omega a) (h : IsCohen M X a P) (p q : P.Conditions)
    (k : ¬ Clash (p.val : Set ZFSet.{u}) (q.val : Set ZFSet.{u})) :
    ∃ u : P.Conditions, P.le u p ∧ P.le u q := by
  obtain ⟨d,dm,ds,da,f⟩ := prep_size B v h p
  obtain ⟨e,em,es,b,g⟩ := prep_size B v h q
  have m := B.space.union (P.down P.carrier_mem p.property) (P.down P.carrier_mem q.property)
  have s : Small M a (d ∪ e) :=
    ⟨omega,v.next.1,B.omega_square.sum B dm em da b⟩
  have z : p.val ∪ q.val ∈ P.carrier := by
    refine (h.cond _).mpr ⟨m,_,B.space.union dm em,
      fun _ t => (mem_union.mp t).elim (fun a => ds a) (fun a => es a),s,?_,?_⟩
    · intro r hr
      rcases mem_union.mp hr with u|u
      · obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (f.1 u)
        exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl i),j⟩
      obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (g.1 u)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr i),j⟩
    intro x hx
    have eq {i j} (u : pair x i ∈ p.val) (w : pair x j ∈ q.val) : i = j :=
      Classical.byContradiction (fun ne => k ⟨_,_,_,(pair_mem_prod.mp (f.1 u)).2,
        (pair_mem_prod.mp (g.1 w)).2,u,w,ne⟩)
    rcases mem_union.mp hx with t|t
    · obtain ⟨y,j,_⟩ := f.2 _ t
      exact ⟨y,mem_union.mpr (.inl j),fun _ z =>
        (mem_union.mp z).elim (fun u => func_single f u j) (fun u => (eq j u).symm)⟩
    obtain ⟨y,j,_⟩ := g.2 _ t
    exact ⟨y,mem_union.mpr (.inr j),fun _ z =>
      (mem_union.mp z).elim (fun u => eq u j) (fun u => func_single g u j)⟩
  exact ⟨⟨_,z⟩,(h.order _ _).mpr (fun _ t => mem_union.mpr (.inl t)),
    (h.order _ _).mpr (fun _ t => mem_union.mpr (.inr t))⟩

include B in
theorem product_clash (J : IsProduct P Q R) (v : StepBound M omega a)
    (h : IsCohen M X a P) (w : IsCohen M Y omega Q) (p p' : P.Conditions)
    (q q' : Q.Conditions)
    (apart : ∀ u : R.Conditions, R.le u (J.pack p q) → R.le u (J.pack p' q') → False) :
    Clash (p.val : Set ZFSet.{u}) (p'.val : Set ZFSet.{u}) ∨
    Clash (q.val : Set ZFSet.{u}) (q'.val : Set ZFSet.{u}) := by
  by_contra z
  obtain ⟨r,u,u'⟩ := prep_merge B v h p p' (fun e => z (.inl e))
  obtain ⟨s,t,t'⟩ := IsCohen.merge B w q q' (fun e => z (.inr e))
  exact apart (J.pack r s) ((J.order _ _ _ _).mpr ⟨u,t⟩) ((J.order _ _ _ _).mpr ⟨u',t'⟩)

end IU1634.Internal
