import ReserveRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S i j k x : ZFSet.{u}} {P : Plain M a b c}

def Activates (M w i j x : ZFSet.{u}) := ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M,
  Pieces M w A R D S ∧ pair i x ∈ S ∧ j ∈ D ∧ pair j x ∉ S ∧
    ∃ k ∈ M, k ∈ D ∧ ¬ j = k ∧ pair k x ∈ S

include B in
theorem switch_tier (v : Levels M l a b c t) (u : i ∈ c) (w : j ∈ c)
    (y : k ∈ c) (a' : x ∈ a) :
    let E := insert j (insert i {k})
    let T := prod (insert i {k}) {x}
    E ∈ M ∧ T ∈ M ∧ Tier M c b a E T := by
  have s := (v.steps B).1
  have cm := v.third.1
  have km := B.transitive cm y
  have xm := B.transitive v.first.1 a'
  have xb := v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ a'
  have l : AtMost M omega {k} := ⟨singleton_in B.space km,B.singleton_bound s.base km⟩
  have m := l.insert B s.base (B.transitive cm u)
  have n := m.insert B s.base (B.transitive cm w)
  have d := singleton_in B.space xm
  have z : (∅ : ZFSet.{u}) ∈ M := B.transitive B.nat omega_zero
  refine ⟨n.1,B.space.prod m.1 d,?_,⟨_,s.next.1,n.2⟩,?_,?_⟩
  · intro r t
    rcases mem_insert_iff.mp t with rfl|t
    · exact w
    rcases mem_insert_iff.mp t with rfl|t
    · exact u
    exact (mem_singleton.mp t).symm ▸ y
  · intro z t
    obtain ⟨_,u,_,k,rfl⟩ := mem_prod.mp t
    exact pair_mem_prod.mpr ⟨mem_insert_iff.mpr (.inr u),(mem_singleton.mp k).symm ▸ xb⟩
  intro r _
  by_cases h : r ∈ (insert i {k} : ZFSet.{u})
  · exact ⟨_,d,fun _ g => (mem_singleton.mp g).symm ▸ xb,⟨_,s.next.1,B.singleton_bound s.base xm⟩,
      fun _ _ => (pair_mem_prod.trans (and_iff_right h)).symm⟩
  exact ⟨_,z,null_sub _,⟨_,s.next.1,B.below_sub z B.nat (null_sub _)⟩,fun _ _ =>
    ⟨fun g => (notMem_empty _ g).elim,fun g => (h (pair_mem_prod.mp g).1).elim⟩⟩

theorem switch_locks (b : ZFSet.{u}) (y : k ∉ D) (fresh : ∀ r, pair r x ∉ S) :
    Locks b (D ∪ insert j (insert i {k})) (S ∪ prod (insert i {k}) {x}) D S := by
  refine ⟨fun _ t => mem_union.mpr (.inl t),fun _ t => mem_union.mpr (.inl t),?_⟩
  intro r m u w ne z _
  have aux {d} (h : d ∈ D) (l : pair d z ∈ prod (insert i {k}) {x}) : d = i ∧ z = x := by
    obtain ⟨a,t⟩ := pair_mem_prod.mp l
    exact ⟨(mem_insert_iff.mp a).resolve_right (fun g => y (mem_singleton.mp g ▸ h)),mem_singleton.mp t⟩
  refine ⟨?_,fun t => ⟨mem_union.mpr (.inl t.1),mem_union.mpr (.inl t.2)⟩⟩
  rintro ⟨s,t⟩
  rcases mem_union.mp s with s|s <;> rcases mem_union.mp t with t|t
  · exact ⟨s,t⟩
  · exact (fresh r ((aux w t).2 ▸ s)).elim
  · exact (fresh u ((aux m s).2 ▸ t)).elim
  exact (ne ((aux m s).1.trans (aux w t).1.symm)).elim


include B in
theorem switch_dense (v : Levels M l a b c t) (h : Form P p A R D S)
    (cov : CoversTop M a (Raw p A R D S) i) (u : i ∈ c) (w : j ∈ c) (ne : i ≠ j) :
    ∃ y : P.full.Conditions, P.full.le y ⟨_,h.mem⟩ ∧ ∃ x ∈ a, Activates M y.val i j x := by
  have s := v.steps B
  have r := v.bc B
  obtain ⟨pm,points⟩ := tier_points B s.1 r.2 r.1 h.inner h.thin h.second
  obtain ⟨x,a',n⟩ := missing_point B s.1 pm
  have fresh (z) (t : pair z x ∈ S) := n (points _ _ t)
  have d : AtMost M omega D := ⟨h.inner,s.1.reduce B h.inner h.second.2.1⟩
  have t : AtMost M a A := ⟨h.outer,s.2.1.reduce B h.outer h.first.2.1⟩
  have g := t.sum B (d.up B s.1) s.2.1.base
  have m := g.insert B s.2.1.base (B.transitive v.third.1 w)
  obtain ⟨k,y,l⟩ := missing_point B s.2.2 (m.up B s.2.1)
  have z : k ∉ A ∪ D := fun q => l (mem_insert_iff.mpr (.inr q))
  have q : j ≠ k := fun eq => l (mem_insert_iff.mpr (.inl eq.symm))
  have xm := B.transitive v.first.1 a'
  have xb := v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ a'
  have sz : AtMost M a {x} := ⟨singleton_in B.space xm,B.singleton_bound s.2.1.base xm⟩
  obtain ⟨Y,Z,f,o,_,e⟩ := h.fresh B v y (fun g => z (mem_union.mpr (.inl g))) sz
    (fun _ t => (mem_singleton.mp t).symm ▸ xb)
  obtain ⟨em,tm,l'⟩ := switch_tier B v u w y a'
  let E : ZFSet.{u} := insert j (insert i {k})
  let T := prod (insert i {k}) {x}
  have sub : T ⊆ Z := by
    intro z a
    obtain ⟨r,b,_,c,rfl⟩ := mem_prod.mp a
    rcases mem_insert_iff.mp b with rfl|b
    · rw [mem_singleton.mp c]
      exact o.2.1 ((covers_raw cov).2 x xm a')
    rw [mem_singleton.mp b]
    exact e _ c
  have hh : Form P p Y Z (D ∪ E) (S ∪ T) :=
    ⟨h.add,f.outer,f.top,B.space.union h.inner em,B.space.union h.thin tm,
      f.first,plain_tier B v h.inner h.thin em tm h.second l',
      fun _ a => (mem_union.mp a).elim (fun z => f.agrees z) (fun z => sub z)⟩
  have kt : k ∈ (insert i {k} : ZFSet.{u}) :=
    mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
  have kt' : k ∈ E := mem_insert_iff.mpr (.inr kt)
  refine ⟨⟨_,hh.mem⟩,hh.le B h (P.add.refl _) o
    (switch_locks b (fun g => z (mem_union.mpr (.inr g))) fresh),x,a',
    _,hh.outer,_,hh.top,_,hh.inner,_,hh.thin,hh.pieces B,
    mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_insert_iff.mpr (.inl rfl),mem_singleton.mpr rfl⟩)),
    mem_union.mpr (.inr (mem_insert_iff.mpr (.inl rfl))),?_,_,B.transitive v.third.1 y,
    mem_union.mpr (.inr kt'),q,mem_union.mpr (.inr (pair_mem_prod.mpr ⟨kt,mem_singleton.mpr rfl⟩))⟩
  intro a
  have jt := (pair_mem_prod.mp ((mem_union.mp a).resolve_left (fresh j))).1
  exact (mem_insert_iff.mp jt).elim (fun t => ne t.symm) (fun t => q (mem_singleton.mp t))

end IU1634.Internal
