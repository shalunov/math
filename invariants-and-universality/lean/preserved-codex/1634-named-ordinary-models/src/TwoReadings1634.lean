import ErasePoint1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S k i x : ZFSet.{u}} {P : Plain M a b c}

include B in
theorem twin_point (v : Levels M l a b c t) (h : Form P p A R D S)
    (u : i ∈ c) (e : pair i x ∈ R) (m : x ∈ a) (fresh : ∀ j, pair j x ∉ S)
    (y : k ∈ c) (n : k ∉ A ∪ D) :
    ∃ z : P.full.Conditions, P.full.le z ⟨_,h.mem⟩ ∧ ThinHas M z.val i x ∧ ThinHas M z.val k x := by
  have xm := B.transitive v.first.1 m
  have xb := (pair_mem_prod.mp (h.first.2.2.1 e)).2
  have w := (v.steps B).2.1.base
  have sz : AtMost M a {x} := ⟨singleton_in B.space xm,B.singleton_bound w xm⟩
  obtain ⟨Y,Z,f,o,_,g⟩ := h.fresh B v y (fun t => n (mem_union.mpr (.inl t))) sz
    (fun _ t => (mem_singleton.mp t).symm ▸ xb)
  obtain ⟨em,tm,l⟩ := switch_tier B v u u y m
  let E : ZFSet.{u} := insert i (insert i {k})
  let T := prod (insert i {k}) {x}
  have sub : T ⊆ Z := by
    intro z a
    obtain ⟨r,b,_,c,rfl⟩ := mem_prod.mp a
    rcases mem_insert_iff.mp b with rfl|b
    · rw [mem_singleton.mp c]
      exact o.2.1 e
    rw [mem_singleton.mp b]
    exact g _ c
  have q : Form P p Y Z (D ∪ E) (S ∪ T) :=
    ⟨h.add,f.outer,f.top,B.space.union h.inner em,B.space.union h.thin tm,
      f.first,plain_tier B v h.inner h.thin em tm h.second l,
      fun _ a => (mem_union.mp a).elim (fun z => f.agrees z) (fun z => sub z)⟩
  have hit (j) (t : j ∈ (insert i {k} : ZFSet.{u})) : ThinHas M (Raw p Y Z (D ∪ E) (S ∪ T)) j x :=
    ⟨_,q.outer,_,q.top,_,q.inner,_,q.thin,q.pieces B,
      mem_union.mpr (.inr (pair_mem_prod.mpr ⟨t,mem_singleton.mpr rfl⟩))⟩
  exact ⟨⟨_,q.mem⟩,q.le B h (P.add.refl _) o (switch_locks b (fun t => n (mem_union.mpr (.inr t))) fresh),
    hit _ (mem_insert_iff.mpr (.inl rfl)),hit _ (mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)))⟩

include B in
theorem reversible_point (v : Levels M l a b c t) (p : P.full.Conditions) (u : i ∈ c)
    (cov : CoversTop M a p.val i) :
    ∃ x ∈ a, ∃ z : P.full.Conditions, P.full.le z p ∧ ThinHas M z.val i x ∧
      ∀ r : P.full.Conditions, P.full.le r z → ∃ y : P.full.Conditions, P.full.le y p ∧
        Blocked M y.val i x ∧ ∀ s : P.full.Conditions, P.full.le r s →
          ¬ Occupied M s.val i → P.full.le y s := by
  obtain ⟨q,A,R,D,S,e,h⟩ := to_form P p.property
  obtain rfl : p = ⟨_,h.mem⟩ := Subtype.ext e
  have m := v.steps B
  have rank := v.bc B
  obtain ⟨l,points⟩ := tier_points B m.1 rank.2 rank.1 h.inner h.thin h.second
  obtain ⟨x,t,o⟩ := missing_point B m.1 l
  have f (j) (a : pair j x ∈ S) := o (points j x a)
  have a' : AtMost M a A := ⟨h.outer,m.2.1.reduce B h.outer h.first.2.1⟩
  have d' : AtMost M omega D := ⟨h.inner,m.1.reduce B h.inner h.second.2.1⟩
  obtain ⟨k,y,n⟩ := missing_point B m.2.2 ((a'.sum B (d'.up B m.1) m.2.1.base).up B m.2.1)
  have xm := B.transitive v.first.1 t
  have im := B.transitive v.third.1 u
  have ne : i ≠ k := fun e => n (mem_union.mpr (.inl (e ▸ (covers_raw cov).1)))
  obtain ⟨z,g,a,b⟩ := twin_point B v h u ((covers_raw cov).2 _ xm t) t f y n
  refine ⟨_,t,z,g,a,?_⟩
  intro r w
  have p := thin_mono B z r w a
  have q := thin_mono B z r w b
  obtain ⟨_,_,_,_,_,e,d⟩ := to_form P r.property
  obtain rfl : r = ⟨_,d.mem⟩ := Subtype.ext e
  exact ⟨⟨_,(d.erase B v im xm).mem⟩,d.erase_le B v im xm _
    (P.full.trans (p := ⟨_,d.mem⟩) (q := z) (r := ⟨_,h.mem⟩) w g) (fun e => f _ (thin_raw e)),
    erase_block B v d im xm (thin_raw p) ne (thin_raw q),
    fun s l n => d.erase_le B v im xm s l (fun e => n (thin_occupied B s e))⟩

end IU1634.Internal
