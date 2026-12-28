import TraceRefinement1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r p b i j n m d s t c z : ZFSet.{u}}
    (w : IsPair P V f r R) {x : R.Conditions}

include B w in
theorem add_open (vm : V ∈ M) (h : t ∈ prod V V) (l : n ∈ omega) (u : m ∈ omega)
    (a : Entry P V f r x.val p b i j) (k : tuple n m t ∉ j) :
    ∃ y : R.Conditions, R.le y x ∧ ∃ b' i' c, Entry P V f r y.val p b' i' j ∧
      tuple n m c ∈ i' ∧ Plays M t b' c := by
  let S : Set ZFSet.{u} := {s | tuple n m s ∈ j}
  have fin : S.Finite := Set.Finite.preimage
    (fun _ _ _ _ e => (tuple_eq (i := n) (j := m) e).2.2) (finite_domain (fin_mem.mp a.neg).2.2)
  obtain ⟨v,le,b',c,g,y,d,s⟩ := fit_finite B w vm h a S fin (fun z l =>
    ⟨(pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp a.neg).1 l)).2).2,fun e => k (e.symm ▸ l)⟩)
  have cm := (fin_mem.mp y).2.1
  have em := B.space.pairing (B.transitive B.nat l) (B.space.pairing (B.transitive B.nat u) cm)
  let i' := insert (tuple n m c) i
  have o : i' ∈ opens M := fin_add B g.pos em
    (pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨u,y⟩⟩)
  have bm := (fin_mem.mp g.bits).2.1
  have jm := (fin_mem.mp g.neg).2.1
  have w' := record_more B bm (fin_mem.mp g.pos).2.1 jm bm (fin_mem.mp o).2.1 jm
    (fun _ h => h) (fun _ h => mem_insert_of_mem _ h) (fun _ h => h)
  have t' : Entry P V f r (pair p (tuple b' i' j)) p b' i' j := by
    refine ⟨g.base,g.bits,o,g.neg,rfl,g.func,past_more w' g.past,?_⟩
    intro n' r m' t z q c' e l' u'
    rcases mem_insert_iff.mp u' with eq|l
    · obtain ⟨rfl,rfl,rfl⟩ := tuple_eq eq
      exact s _ l'
    exact g.apart _ r _ t _ q _ e l' l
  let y : R.Conditions := ⟨_,entry_ok w t'⟩
  exact ⟨y,R.trans (p := y) (q := v) (r := x) (same_base B w g t' w') le,_,_,_,t',mem_insert _ _,d⟩

theorem event_fresh (a : i ∈ opens M) (n : ZFSet.{u}) :
    ∃ m ∈ omega, ∀ c, tuple n m c ∉ i := by
  classical
  let index := fun z : ZFSet.{u} => if h : ∃ m, ∃ c, z = tuple n m c then h.choose else ∅
  have f := (finite_domain (fin_mem.mp a).2.2).image index
  obtain ⟨k,_,h⟩ := Set.infinite_univ.exists_notMem_finite (f.preimage
    (Set.injOn_of_injective number_injective.{u}))
  refine ⟨_,number_mem k,?_⟩
  intro c e
  apply h
  refine ⟨_,e,?_⟩
  have y : ∃ m, ∃ c', tuple n (number k) c = tuple n m c' := ⟨_,_,rfl⟩
  unfold index
  rw [dite_eq_left y]
  obtain ⟨_,a⟩ := y.choose_spec
  exact (tuple_eq a).2.1.symm


include B w in
theorem add_exclusion (vm : V ∈ M) (h : t ∈ prod V V) (l : n ∈ omega)
    (a : Entry P V f r x.val p b i j) (dm : d ∈ M)
    (o : pair (pair p t) d ∈ f) (u : Contains M r (tuple b i j) n d) :
    ∃ y : R.Conditions, R.le y x ∧ ∃ j', Entry P V f r y.val p b i j' ∧
      ∃ m ∈ omega, tuple n m t ∈ j' := by
  obtain ⟨m,k,z⟩ := event_fresh a.pos n
  have tm := B.transitive (B.space.prod vm vm) h
  have em := B.space.pairing (B.transitive B.nat l) (B.space.pairing (B.transitive B.nat k) tm)
  let j' := insert (tuple n m t) j
  have neg : j' ∈ negs M V := fin_add B a.neg em
    (pair_mem_prod.mpr ⟨l,pair_mem_prod.mpr ⟨k,h⟩⟩)
  have bm := (fin_mem.mp a.bits).2.1
  have im := (fin_mem.mp a.pos).2.1
  have w' := record_more B bm im (fin_mem.mp a.neg).2.1 bm im (fin_mem.mp neg).2.1
    (fun _ h => h) (fun _ h => h) (fun _ h => mem_insert_of_mem _ h)
  have e : Entry P V f r (pair p (tuple b i j')) p b i j' := by
    refine ⟨a.base,a.bits,a.pos,neg,rfl,a.func,?_,?_⟩
    · apply past_more w'
      intro x y v k d' dm' b
      rcases mem_insert_iff.mp b with e|q
      · obtain ⟨rfl,rfl,rfl⟩ := tuple_eq e
        exact ⟨_,dm,o,u⟩
      exact a.past x y v k d' dm' q
    intro x y v k d' dm' c cm r s
    rcases mem_insert_iff.mp r with e|q
    · obtain ⟨rfl,rfl,rfl⟩ := tuple_eq e
      exact (z _ s).elim
    exact a.apart _ y _ k _ dm' _ cm q s
  exact ⟨⟨_,entry_ok w e⟩,same_base B w a e w',_,e,m,k,mem_insert _ _⟩

end IU1634.Internal
