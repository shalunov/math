import IU1643Models

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL IUActualGroundForcing IUActualGroundForcing.Membership
variable {D : Book} {M : Set V} {G : Set P}

theorem split_condition (D : Book) (p : P) :
    ∃ q r, Ext D ⊤ q p ∧ Ext D ⊤ r p ∧ ¬ Compatible D q r := by
  have : Infinite I := aleph0_le_mk_iff.mp (by
    rw [label_card]; exact aleph0_lt_aleph_one.le.trans (le_succ _))
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset p.support
  have h0 : p i = 0 := by simpa only [Finsupp.mem_support_iff,not_not] using hi
  let q (n : ℕ) := p.update i ⟨[n],∅⟩
  have ext (n : ℕ) : Ext D ⊤ (q n) p := by
    refine refine_at (i := i) (same (fun j hj => ?_)) ?_ (fun j hj => ?_)
    · simp [q,(WithTop.coe_lt_coe.mp hj).ne]
    · rw [h0]
      exact move_zero ..
    · simp [q,hj.ne']
  have d (n : ℕ) : Digit i 0 (q n) n := by simp [Digit,q,atN]
  refine ⟨q 0,q 1,ext _,ext _,?_⟩
  rintro ⟨s,a,b⟩
  have t := generic_real D i
  exact Nat.zero_ne_one (t.2.1 0 s _ _ (t.2.2 _ _ _ _ (d _) a) (t.2.2 _ _ _ _ (d _) b))

def splits (c o : Tm) : Fm :=
  Ab c fun p => Eb c fun q => Eb c fun r =>
    IUActualGroundForcing.Membership.both (member (pack q p) o)
    (IUActualGroundForcing.Membership.both (member (pack r p) o)
      (Ab c fun s => implies (member (pack s q) o) (negation (member (pack s r) o))))

variable (g : Ground D M G)

theorem trace_split : ∀ p : (internal g).Conditions, ∃ q r : (internal g).Conditions,
    (internal g).le q p ∧ (internal g).le r p ∧
    ∀ s : (internal g).Conditions, (internal g).le s q → ¬(internal g).le s r := by
  let φ := splits (bound 0) (bound 1) 2
  have sat : ambient [orderCode D,codes Set.univ] φ := by
    intro z hz
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨q,r,a,b,w⟩ := split_condition D p.val
    refine ⟨_,(mem_codes q _).mpr (Set.mem_univ _),_,(mem_codes r _).mpr (Set.mem_univ _),
      (mem_order ..).mpr a,(mem_order ..).mpr b,?_⟩
    intro y hy u v
    obtain ⟨s,rfl⟩ := ZFSet.mem_range.mp hy
    exact w ⟨s.val,(mem_order ..).mp u,(mem_order ..).mp v⟩
  have h := (transfer g φ (l := [orderCode D,codes Set.univ])
    (by simp [elem,g.relation,g.conditions])).mpr sat
  intro p
  obtain ⟨q,hq,r,hr,a,b,t⟩ := h _ p.property
  exact ⟨⟨q,hq⟩,⟨r,hr⟩,a,b,fun s => t _ s.property⟩

theorem difference {x y : V} (hx : x ∈ world g) (hy : y ∈ world g) :
    ∃ z ∈ world g, ∀ w ∈ world g, w ∈ z ↔ w ∈ x ∧ w ∉ y := by
  let φ := (IUActualGroundForcing.Membership.A fun s =>
    IUActualGroundForcing.Membership.A fun t => separate s fun w => negation (member w t)) 0
  have a : ambient [] φ := fun s t => sepV s fun w => w ∉ t
  exact ((transfer g φ (l := []) (by simp [elem])).mpr a) x hx y hy

/-- The constructed generic set itself certifies strict inclusion. -/
theorem proper_extension : world g ⊂ extensionM g := by
  refine ⟨ground_in_extension g,fun h => ?_⟩
  have bad := h (generic_in_extension g)
  let J := internal g
  obtain ⟨s,hs,e⟩ := difference g J.carrier_mem bad
  have step (p : J.Conditions) : p.val ∈ s ↔ p ∉ filterM g := by
    rw [e _ (J.down J.carrier_mem p.property),and_iff_right p.property,mem_filterSet]
  have dense (p : J.Conditions) : ∃ q : J.Conditions, J.le q p ∧ q.val ∈ s := by
    obtain ⟨q,r,hq,hr,no⟩ := trace_split g p
    by_cases a : q ∈ filterM g
    · refine ⟨r,hr,(step _).mpr fun b => ?_⟩
      obtain ⟨w,_,u,v⟩ := (genericM g).directed a b
      exact no w u v
    · exact ⟨q,hq,(step _).mpr a⟩
  have sub : s ⊆ J.carrier := fun w hw => ((e w (J.down hs hw)).mp hw).1
  obtain ⟨p,a,b⟩ := (genericM g).meets hs sub dense
  exact (step p).mp b a

end
end InvariantsUniversality.FixedMoving.Iteration
