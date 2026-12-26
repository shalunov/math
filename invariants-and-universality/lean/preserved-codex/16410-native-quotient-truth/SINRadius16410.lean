import FiniteConditions16410
import InternalMetric

/-! Actual finite products, comparison of their finite representatives,
and the unreduced rational sum in the original internal radius ABI.
There is no use of metatheoretic natural-number arithmetic. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem dProduct (M : ZFCModel.{0}) (a b p : Nat) :
    M.D (fun s => M.Product (s a) (s b) (s p)) := by
  unfold Sets.Product
  sets16410

private theorem union_pair_mem (x a b : M.obj) :
    M.mem x (M.sUnion (M.pair a b)) ↔ M.mem x a ∨ M.mem x b := by
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨t,h,p⟩
    rcases (M.laws.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl p
    · exact .inr p
  · rintro (h|h)
    · exact ⟨a,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨b,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩

private theorem row (t A : M.obj) : ∃ R, (∀ z, M.mem z R ↔
    ∃ x, M.mem x A ∧ z = M.ordered t x) ∧ M.AtMost R A := by
  obtain ⟨R,hR⟩ := M.cartesian (M.singleton t) A
  have read (z) : M.mem z R ↔ ∃ x, M.mem x A ∧ z = M.ordered t x := by
    constructor
    · intro hz
      obtain ⟨u,x,hu,hx,e⟩ := (hR z).mp hz
      have eq := ((M.laws.pair_spec _ _ _).mp hu).elim id id
      exact ⟨x,hx,eq ▸ e⟩
    · rintro ⟨x,hx,rfl⟩
      exact (hR _).mpr ⟨t,x,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hx,rfl⟩
  obtain ⟨r,hr⟩ := M.relate R A (M.env t) (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
  exact ⟨R,read,disjoint_codes hr (fun z hz => (read z).mp hz)
    (fun _ _ _ _ _ _ a b => a.trans b.symm)⟩

private theorem finite_of_bound {A B : M.obj} (h : M.AtMost A B) (f : FiniteSet M B) :
    FiniteSet M A := by
  obtain ⟨n,hn,e⟩ := f
  exact finite_of_le (ZFCModel.trans h (small_of_equinum e)) hn

/-- In a possibly nonstandard model every genuine product of two internal
finite ordinals has an internal finite cardinal representative. -/
theorem finite_radius_product {a b p : M.obj} (ha : M.mem a M.omega)
    (hb : M.mem b M.omega) (hp : M.Product a b p) : FiniteSet M p := by
  let P (a : M.obj) := ∀ c, M.Product a b c → FiniteSet M c
  have all : ∀ a, M.mem a M.omega → P a := by
    have coded : M.D (fun s => ∀ p, M.Product (s 0) (s 1) p →
        ∃ n, M.mem n (s 2) ∧ M.Equinum p n) := by
      apply D.every
      apply D.imp (dProduct M 1 2 0)
      exact D.some ((D.atom M 0 4).both (D.equi M 1 0))
    refine M.induct (push b (M.env M.omega))
      (fun s => ∀ p, M.Product (s 0) (s 1) p → ∃ n, M.mem n (s 2) ∧ M.Equinum p n)
      coded ?_ ?_
    · change P M.empty
      intro c hc
      refine finite_of_le (sub_bound ?_) M.laws.infinity.1.1
      intro z hz
      obtain ⟨x,_,hx,_,_⟩ := (hc z).mp hz
      exact (M.laws.empty_spec x hx).elim
    · intro a _ ih
      change P a at ih
      change P (M.succ a)
      intro c hc
      obtain ⟨A,hA⟩ := M.cartesian a b
      obtain ⟨B,hB,leB⟩ := row a b
      have eq : M.sUnion (M.pair A B) = c := by
        apply M.laws.ext
        intro z
        rw [union_pair_mem]
        refine ⟨?_,?_⟩
        · rintro (zA|zB)
          · obtain ⟨x,y,hx,hy,e⟩ := (hA z).mp zA
            exact (hc z).mpr ⟨x,y,(M.mem_succ a x).mpr (.inl hx),hy,e⟩
          · obtain ⟨y,hy,e⟩ := (hB z).mp zB
            exact (hc z).mpr ⟨a,y,(M.mem_succ a a).mpr (.inr rfl),hy,e⟩
        · rintro h
          obtain ⟨x,y,hx,hy,e⟩ := (hc z).mp h
          rcases (M.mem_succ a x).mp hx with hx|rfl
          · exact .inl ((hA z).mpr ⟨x,y,hx,hy,e⟩)
          · exact .inr ((hB z).mpr ⟨y,hy,e⟩)
      exact eq ▸ finite_union (ih A hA) (finite_of_le leB hb)
  exact all a ha p hp

theorem finite_tagged_sum {a b : M.obj} (ha : FiniteSet M a) (hb : FiniteSet M b) :
    ∃ c, FiniteSet M c ∧ ∀ z, M.mem z c ↔
      (∃ x, M.mem x a ∧ z = M.ordered M.empty x) ∨
      (∃ x, M.mem x b ∧ z = M.ordered M.one x) := by
  obtain ⟨A,hA,bA⟩ := row M.empty a
  obtain ⟨B,hB,bB⟩ := row M.one b
  refine ⟨M.sUnion (M.pair A B),finite_union (finite_of_bound bA ha) (finite_of_bound bB hb),?_⟩
  intro z
  rw [union_pair_mem,hA,hB]

private theorem member_of_nonzero {n : M.obj} (e : n ≠ M.empty) : ∃ x, M.mem x n := by
  apply Classical.byContradiction
  intro h
  apply e
  exact M.laws.ext _ _ fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,
    fun hx => (M.laws.empty_spec _ hx).elim⟩

private theorem product_member {a b p : M.obj} (hp : M.Product a b p)
    (ha : a ≠ M.empty) (hb : b ≠ M.empty) : ∃ x, M.mem x p := by
  obtain ⟨x,hx⟩ := member_of_nonzero ha
  obtain ⟨y,hy⟩ := member_of_nonzero hb
  exact ⟨_,(hp _).mpr ⟨x,y,hx,hy,rfl⟩⟩

/-- The exact positive rational numerator and denominator required by
`Radius.sum`, using the printed disjoint union rather than new fractions. -/
theorem radius_sum_exists (q r : Radius M) : ∃ s : Radius M, q.sum r s := by
  obtain ⟨a,ha⟩ := M.cartesian q.num r.den
  obtain ⟨b,hb⟩ := M.cartesian r.num q.den
  obtain ⟨c,⟨i,hi,ei⟩,hc⟩ := finite_tagged_sum
    (finite_radius_product q.numNat r.denNat ha) (finite_radius_product r.numNat q.denNat hb)
  obtain ⟨d,hd⟩ := M.cartesian q.den r.den
  obtain ⟨j,hj,ej⟩ := finite_radius_product q.denNat r.denNat hd
  obtain ⟨x,hx⟩ := product_member ha q.numPos r.denPos
  obtain ⟨y,hy⟩ := product_member hd q.denPos r.denPos
  obtain ⟨f,hf,injF,ontoF⟩ := ei
  obtain ⟨g,hg,injG,ontoG⟩ := ej
  have nie : i ≠ M.empty := nonempty_set (hf.2 _ ((hc _).mpr (.inl ⟨x,hx,rfl⟩))).1
  have nje : j ≠ M.empty := nonempty_set (hg.2 _ hy).1
  let s : Radius M := ⟨i,j,hi,hj,nie,nje⟩
  refine ⟨s,a,b,c,d,ha,hb,hc,hd,?_,?_⟩
  · exact ⟨f,hf,injF,ontoF⟩
  · exact ⟨g,hg,injG,ontoG⟩

theorem radius_le_total (q r : Radius M) : q.le r ∨ r.le q := by
  obtain ⟨a,ha⟩ := M.cartesian q.num r.den
  obtain ⟨b,hb⟩ := M.cartesian r.num q.den
  obtain ⟨i,hi,ei⟩ := finite_radius_product q.numNat r.denNat ha
  obtain ⟨j,hj,ej⟩ := finite_radius_product r.numNat q.denNat hb
  rcases M.omega_ord.2.2 _ _ hi hj with e|less|more
  · exact .inl ⟨a,b,ha,hb,ZFCModel.trans (small_of_equinum ei)
      (sym_bound (e.symm ▸ ej))⟩
  · exact .inl ⟨a,b,ha,hb,ZFCModel.trans (small_of_equinum ei)
      (ZFCModel.trans (sub_bound (M.omega_ord.2.1 _ hj _ less)) (sym_bound ej))⟩
  · exact .inr ⟨b,a,hb,ha,ZFCModel.trans (small_of_equinum ej)
      (ZFCModel.trans (sub_bound (M.omega_ord.2.1 _ hi _ more)) (sym_bound ei))⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.finite_radius_product
#print axioms IU16410.SINMetric.finite_tagged_sum
#print axioms IU16410.SINMetric.radius_sum_exists
#print axioms IU16410.SINMetric.radius_le_total
