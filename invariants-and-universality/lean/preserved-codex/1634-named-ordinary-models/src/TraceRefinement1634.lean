import TraceLiterals1634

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

include B in
theorem fin_add {K} (h : c ∈ fin M K) (m : z ∈ M) (e : z ∈ K) : insert z c ∈ fin M K := by
  obtain ⟨sub,a,b⟩ := fin_mem.mp h
  exact fin_mem.mpr ⟨fun _ l => (mem_insert_iff.mp l).elim (fun q => q.symm ▸ e) (fun u => sub u),
    insert_in B.space m a,small_insert B.space B.nat omega_closed m b⟩

include B in
theorem empty_fin {K} : ∅ ∈ fin M (K : ZFSet.{u}) := by
  have m := B.transitive B.nat omega_zero
  exact fin_mem.mpr ⟨fun _ h => (notMem_empty _ h).elim,m,B.finite_small m (by simp)⟩

include B in
theorem distinct_slot (vm : V ∈ M) (h : t ∈ prod V V) (k : s ∈ prod V V) (ne : t ≠ s) :
    ∃ a ∈ digits, ∃ u ∈ V, ∃ v ∈ V, AtCoord M ∅ one t a u ∧ AtCoord M ∅ one s a v ∧ u ≠ v := by
  obtain ⟨x,l,y,q,rfl⟩ := mem_prod.mp h
  obtain ⟨z,o,d,r,rfl⟩ := mem_prod.mp k
  by_cases e : x = z
  · exact ⟨_,one_digit,_,q,_,r,⟨_,B.transitive vm l,.inr ⟨rfl,rfl⟩⟩,
      ⟨_,B.transitive vm o,.inr ⟨rfl,rfl⟩⟩,fun g => ne (pair_inj.mpr ⟨e,g⟩)⟩
  exact ⟨_,zero_digit,_,l,_,o,⟨_,B.transitive vm q,.inl ⟨rfl,rfl⟩⟩,
    ⟨_,B.transitive vm r,.inl ⟨rfl,rfl⟩⟩,e⟩

include B w in
theorem add_literal (vm : V ∈ M) (h : t ∈ prod V V) (k : s ∈ prod V V) (ne : t ≠ s)
    (a : Entry P V f r x.val p b i j) (u : c ∈ cyls M) (l : Plays M t b c) :
    ∃ y : R.Conditions, R.le y x ∧ ∃ b' c', Entry P V f r y.val p b' i j ∧
      c' ∈ cyls M ∧ c ⊆ c' ∧ Plays M t b' c' ∧ Avoid M ∅ one b' s c' := by
  obtain ⟨d,h₀,z,h₁,v,h₂,g,o,e⟩ := distinct_slot B vm h k ne
  obtain ⟨n,bn,r,k⟩ := a.fresh z v
  obtain ⟨q,u',a'⟩ := IsPair.put B.space w B.nat vm B.bits a (pair_mem_prod.mpr ⟨h₁,bn⟩) one_digit r
  obtain ⟨y,v',a''⟩ := IsPair.put B.space w B.nat vm B.bits a' (pair_mem_prod.mpr ⟨h₂,bn⟩) zero_digit
    (fun t h => (mem_insert_iff.mp h).elim (fun m => e (pair_inj.mp (pair_inj.mp m).1).1.symm) (k t))
  have le := R.trans (p := y) (q := q) (r := x) v' u'
  have dm := B.transitive B.bits h₀
  have nm := B.transitive B.nat bn
  have om := B.transitive B.bits one_digit
  have tm := B.space.pairing nm om
  have zm := B.transitive vm h₁
  refine ⟨y,le,_,insert (tuple d n one) c,a'',fin_add B u
    (B.space.pairing dm tm) (pair_mem_prod.mpr ⟨h₀,pair_mem_prod.mpr ⟨bn,one_digit⟩⟩),
    fun _ h => mem_insert_of_mem _ h,?_,?_⟩
  · intro z' m e
    rcases mem_insert_iff.mp e with rfl|h
    · exact ⟨_,dm,_,nm,_,tm,rfl,rfl,_,zm,g,_,B.space.pairing zm nm,rfl,
        mem_insert_of_mem _ (mem_insert _ _)⟩
    exact plays_mono l (bit_mono w le (a.read B.space) (a''.read B.space)) _ m h
  exact ⟨_,dm,_,nm,_,om,mem_insert _ _,_,B.transitive vm h₂,o,_,B.transitive B.nat omega_zero,
    zero_ne_one,mem_insert _ _⟩


include B w in
theorem fit_finite (vm : V ∈ M) (h : t ∈ prod V V) (a : Entry P V f r x.val p b i j)
    (S : Set ZFSet.{u}) (fin : S.Finite) (sub : ∀ s ∈ S, s ∈ prod V V ∧ t ≠ s) :
    ∃ y : R.Conditions, R.le y x ∧ ∃ b' c, Entry P V f r y.val p b' i j ∧
      c ∈ cyls M ∧ Plays M t b' c ∧ ∀ s ∈ S, Avoid M ∅ one b' s c := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨x,R.refl _,b,∅,a,empty_fin B,fun _ _ v => (notMem_empty _ v).elim,fun _ v => v.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨q,l,b',c,u,v,m,s⟩ := ih (fun t a => sub t (Set.mem_insert_of_mem _ a))
    obtain ⟨k,e⟩ := sub _ (Set.mem_insert _ _)
    obtain ⟨y,d,b'',c',g,j,p,i,r⟩ := add_literal B w vm h k e u v m
    refine ⟨y,R.trans (p := y) (q := q) (r := x) d l,_,_,g,j,i,?_⟩
    intro z' s'
    rcases Set.mem_insert_iff.mp s' with rfl|t
    · exact r
    obtain ⟨_,a,_,b,_,c,v,f⟩ := avoid_more (bit_mono w d (u.read B.space) (g.read B.space)) (s z' t)
    exact ⟨_,a,_,b,_,c,p v,f⟩

end IU1634.Internal
