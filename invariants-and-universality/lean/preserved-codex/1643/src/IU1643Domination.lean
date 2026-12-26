import IU1643Counts

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open InvariantsUniversality.UnequalAxes
variable {D : Book} {i : I} {N : Name}

def Below (i : I) (N : Name) :=
  ∀ (n : ℕ) (p : P) (m : ℕ), (p,m) ∈ (N n).val → ∀ j ∈ p.support, j < i

theorem bounded (N : Name) : ∃ i, Below i N := by
  let U : Set I := ⋃ n : ℕ, ⋃ w ∈ (N n).val, (w.1.support : Set I)
  have cnt : U.Countable := Set.countable_iUnion fun n =>
    (N n).property.biUnion fun w _ => w.1.support.countable_toSet
  have card : #U < (succ ℵ₁).ord.cof := by
    rw [(isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
    exact (mk_le_aleph0_iff.mpr cnt.to_subtype).trans_lt
      (aleph0_lt_aleph_one.trans (lt_succ _))
  obtain ⟨b,e⟩ := small_family_bounded_in_ordinal card (Subtype.val : U → I)
  have : NoMaxOrder I := Cardinal.noMaxOrder (aleph0_lt_aleph_one.le.trans (le_succ _))
  obtain ⟨i,hi⟩ := exists_gt b
  refine ⟨i,fun n p m h j hj => ?_⟩
  have hj' : j ∈ U := Set.mem_iUnion.mpr ⟨n,Set.mem_biUnion h hj⟩
  exact (e ⟨j,hj'⟩).trans_lt hi

theorem read_below (h : Below i N) (n : ℕ) (p : P) (m : ℕ) :
    Read (Ext D i) N n p m ↔ Read (Ext D ⊤) N n p m := by
  constructor
  · rintro ⟨q,hq,g⟩
    refine ⟨q,hq,ext_iff.mpr fun j _ => ?_⟩
    by_cases e : q j = 0
    · rw [e]; exact move_zero ..
    exact ext_iff.mp g j (WithTop.coe_lt_coe.mpr
       (h n q m hq j (Finsupp.mem_support_iff.mpr e)))
  · rintro ⟨q,hq,g⟩
    exact ⟨q,hq,restrict g le_top⟩

theorem valid_below (h : Below i N) (v : Valid (Ext D ⊤) N) : Valid (Ext D i) N := by
  refine ⟨fun p n => ?_,fun p n m l a b => v.2 _ _ _ _
    ((read_below h ..).mp a) ((read_below h ..).mp b)⟩
  obtain ⟨q,m,hq,e⟩ := v.1 p n
  exact ⟨q,m,restrict hq le_top,(read_below h ..).mpr e⟩

abbrev RealName (D : Book) := {f : ℕ → P → ℕ → Prop // Total D f}

/-- Each condition has a refinement committing to a threshold. Past it,
every further decision of the generic digit already decides the lower
digit, and the comparison holds. -/
def Dominates (D : Book) (i : I) (f : RealName D) :=
  ∀ p, ∃ q, Ext D ⊤ q p ∧ ∃ t : ℕ, ∀ n ≥ t, ∀ r, Ext D ⊤ r q →
    ∀ m, Digit i n r m → ∃ l, f.val n r l ∧ l ≤ m

theorem dominates_above (onto : Function.Surjective D) (f : RealName D) :
    ∃ j : I, ∀ i, j ≤ i → Dominates D i f := by
  obtain ⟨N,hN,sub⟩ := nice_real f.property
  obtain ⟨a,ea⟩ := onto N
  obtain ⟨j,hj⟩ := bounded N
  refine ⟨j,fun i hi p => ?_⟩
  have below : Below i N :=
    fun n q m h k hk => (hj n q m h k hk).trans_le hi
  obtain ⟨q,hq,hg⟩ := promise D p i a
  refine ⟨q,hq,(q i).stem.length,?_⟩
  rintro n hn r hr m ⟨e,rfl⟩
  have use := (ext_iff.mp hr i (WithTop.coe_lt_top i)).2.2.2 a hg
  rw [ea] at use
  obtain ⟨l,t,v⟩ := use (valid_below below hN) n hn e
  exact ⟨l,sub _ _ _ ((read_below below ..).mp t),v⟩

theorem forces_large_b (onto : Function.Surjective D) {X : Type} (hx : #X ≤ ℵ₁)
    (F : X → RealName D) : ∃ i : I, Total D (Digit i) ∧ ∀ x, Dominates D i (F x) := by
  choose stage h using fun x => dominates_above onto (F x)
  have card : #X < (succ ℵ₁).ord.cof := by
    rw [(isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
    exact hx.trans_lt (lt_succ _)
  obtain ⟨i,g⟩ := small_family_bounded_in_ordinal card stage
  exact ⟨i,generic_real D i,fun x => h x _ (g x)⟩

end
end InvariantsUniversality.FixedMoving.Iteration
