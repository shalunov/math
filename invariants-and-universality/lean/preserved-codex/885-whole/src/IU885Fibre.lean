import IU885SplitRows

/-! Constant and two-level counting estimates. The induction predicate
is first-order even when the internal ordinal of rows is nonstandard. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {X Y D E T U S i x : M} {a b c : Amount M}

theorem mul_at : IU845.Mul ωₘ a.val b.val i ↔ i = (a*b).val := by
  rw [mul_agree (nat822.mp a.ok) (nat822.mp b.ok)]
  exact ⟨fun p => IU822Internal.zf_mul_unique (zf822 M) p (a.muls b),
    fun h => h.symm ▸ a.muls b⟩

theorem add_at : IU845.Add ωₘ a.val b.val i ↔ i = (a+b).val := by
  rw [add_agree (nat822.mp a.ok) (nat822.mp b.ok)]
  exact ⟨fun p => IU822Internal.zf_add_unique (zf822 M) p (a.adds b),
    fun h => h.symm ▸ a.adds b⟩

def Way (D : M) (a b : Amount M) := (D = ∅ₘ → a ≤ b) ∧ (D ≠ ∅ₘ → b ≤ a)

theorem Way.add {d : Amount M} (m : Way D a b) (n : Way D c d) : Way D (a+c) (b+d) :=
  ⟨fun h => add_le_add (m.1 h) (n.1 h),fun h => add_le_add (m.2 h) (n.2 h)⟩

def Compare (D a b U T : M) :=
  ∃ i j p q, SizeAt U i ∧ SizeAt T j ∧ IU845.Mul ωₘ a i p ∧ IU845.Mul ωₘ b j q ∧
    (D = ∅ₘ → p ∈ₘ q ∨ p = q) ∧ (D ≠ ∅ₘ → q ∈ₘ p ∨ q = p)

theorem compare_iff (k : KFin U) (l : KFin T) :
    Compare D a.val b.val U T ↔ Way D (a*card U) (b*card T) := by
  constructor
  · rintro ⟨i,j,p,q,h,g,m,n,w⟩
    obtain rfl := (sizeAt k).mp h
    obtain rfl := (sizeAt l).mp g
    obtain rfl := mul_at.mp m
    obtain rfl := mul_at.mp n
    exact w
  · exact fun w => ⟨_,_,_,_,(sizeAt k).mpr rfl,(sizeAt l).mpr rfl,
      mul_at.mpr rfl,mul_at.mpr rfl,w⟩

theorem by_row (k : KFin X) (l : KFin Y) (e : Sub E (prod X Y))
    (h : ∀ x, x ∈ₘ X → ∀ S, Slice E x S → Way D (a*card S) b) :
    Way D (a*card E) (b*card X) := by
  have g := Column.k_subset (k.product l) e
  let P := fun T => ∀ U, Rows E T U → Compare D a.val b.val U T
  suffices r : P X from (compare_iff g k).mp (r E (Rows.all e))
  refine kfin_ind k P (by iu884_formula) ?_ ?_
  · intro U r
    rw [r.empty,compare_iff k_empty k_empty,empty_card,mul_zero,mul_zero]
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  intro t x u st hx ax ih F r
  by_cases m : x ∈ₘ t
  · have eq : u = t := ZF.ext fun y => (ax y).trans (or_iff_left_of_imp (fun he => he.symm ▸ m))
    exact eq.symm ▸ ih F (eq ▸ r)
  obtain ⟨U,o⟩ := rows E t
  obtain ⟨S,s⟩ := slice e x
  have kt := Column.k_subset k st
  have ks := Column.k_subset l (s.sub e)
  have ih' := (compare_iff (Column.k_subset g o.sub) kt).mp (ih U o)
  rw [compare_iff (Column.k_subset g r.sub) (kt.add ax),o.add g ax m r s ks,
    card_add kt ax m,mul_add,mul_add,mul_one]
  exact ih'.add (h _ hx S s)

theorem part (s : Sub T X) : ∃ U, Sub U X ∧ (∀ p, p ∈ₘ U ↔ p ∈ₘ X ∧ ¬ p ∈ₘ T) ∧
    Cup U T X ∧ (∀ p, p ∈ₘ U → ¬ p ∈ₘ T) := by
  obtain ⟨U,r⟩ := separation X (fun p => ¬ p ∈ₘ T) (by iu884_formula)
  refine ⟨U,fun _ p => ((r _).mp p).1,r,?_,fun _ p => ((r _).mp p).2⟩
  intro p
  rw [r]
  exact ⟨fun h => or_iff_not_imp_right.mpr (fun n => ⟨h,n⟩),
    fun h => h.elim And.left (s _)⟩

theorem Rows.bound (k : KFin X) (l : KFin Y) (e : Sub E (prod X Y))
    (r : Rows E T U) (s : Sub T X)
    (h : ∀ x, x ∈ₘ T → ∀ S, Slice E x S → Way D (a*card S) b) :
    Way D (a*card U) (b*card T) := by
  have u : Sub U (prod T Y) := by
    intro p hp
    obtain ⟨x,y,_,hy,rfl⟩ := prod_elim (e _ (r.sub _ hp))
    exact op_mem.mpr ⟨(r.mem.mp hp).2,hy⟩
  refine by_row (Column.k_subset k s) l u (fun x hx S w => h x hx S ?_)
  exact fun y => (w y).trans (by rw [edge_iff,edge_iff,r.mem,and_iff_left hx])

theorem by_bonus (k : KFin X) (l : KFin Y) (e : Sub E (prod X Y)) (s : Sub T X)
    (h : ∀ x, x ∈ₘ X → ∀ S, Slice E x S →
      (¬ x ∈ₘ T → Way D (a*card S) b) ∧ (x ∈ₘ T → Way D (a*card S) (b+c))) :
    Way D (a*card E) (b*card X+c*card T) := by
  obtain ⟨R,v,n,p,j⟩ := part s
  obtain ⟨U,r⟩ := rows E R
  obtain ⟨V,t⟩ := rows E T
  have z := r.bound k l e v (fun x hx S u => (h x (v _ hx) S u).1 ((n _).mp hx).2)
  have w := t.bound k l e s (fun x hx S u => (h x (s _ hx) S u).2 hx)
  have g := Column.k_subset (k.product l) e
  have d : ∀ i, i ∈ₘ U → ¬ i ∈ₘ V := by
    intro i a' b'
    obtain ⟨x,y,_,_,rfl⟩ := prod_elim (e i (r.sub _ a'))
    exact j _ (r.mem.mp a').2 (t.mem.mp b').2
  have c' : Cup U V E := by
    intro i
    refine ⟨fun hi => ?_,fun q => q.elim (r.sub _) (t.sub _)⟩
    obtain ⟨x,y,hx,_,rfl⟩ := prod_elim (e i hi)
    rw [r.mem,t.mem,and_iff_right hi,and_iff_right hi]
    exact (p _).mp hx
  rw [sum_card (Column.k_subset g r.sub) (Column.k_subset g t.sub) d c',
    sum_card (Column.k_subset k v) (Column.k_subset k s) j p,mul_add,mul_add,add_assoc,←add_mul]
  exact z.add w

