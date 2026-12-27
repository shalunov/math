import IU11121CardinalOps
/-! Multiplication by counting internal products, with strict order
and an interpretation theorem for the original NatMul. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

instance : Mul (N V) := ⟨fun a b => number V (V.cartesian a.val b.val).choose⟩

theorem prod_count (ha : FiniteSet V a) (hb : FiniteSet V b) (hp : V.Product a b p) :
    number V p = number V a * number V b := by
  have m := size_spec ha
  have n := size_spec hb
  have t := (V.cartesian (size V a) (size V b)).choose_spec
  exact (number_eq (finite_prod ha hb hp) (finite_prod (finite_num V m.1) (finite_num V n.1) t)).mp
    (antisymm (product_bound hp t (small_of_equinum m.2) (small_of_equinum n.2))
      (product_bound t hp (sym_bound m.2) (sym_bound n.2)))

theorem count_prod (h : V.Product A.val B.val p) : number V p = A * B := by
  rw [prod_count A.finite B.finite h,number_val,number_val]

theorem mul_iff : NatMul V.toSets A.val B.val n ↔ n = (A * B).val := by
  constructor
  · rintro ⟨hn,p,t,e⟩
    have eq := count_eq_num (finite_prod A.finite B.finite t) hn e
    exact eq.symm.trans (congrArg N.val (count_prod (A := A) (B := B) t))
  · rintro rfl
    obtain ⟨p,h⟩ := V.cartesian A.val B.val
    exact ⟨(A*B).num,p,h,((number_eq (finite_prod A.finite B.finite h)
      (A*B).finite).mpr ((count_prod h).trans (number_val _).symm))⟩

theorem times_comm (a b : N V) : a*b = b*a := by
  obtain ⟨p,hp⟩ := V.cartesian a.val b.val
  obtain ⟨q,hq⟩ := V.cartesian b.val a.val
  have le {x y u v : V.obj} (h : V.Product x y u) (k : V.Product y x v) : V.AtMost u v := by
    obtain ⟨R,c⟩ := V.relate u v (V.env x) (fun s =>
      ∃ i j, s 0 = V.ordered i j ∧ s 1 = V.ordered j i) (by sets16410)
    apply disjoint_codes c
    · intro z hz
      obtain ⟨i,j,hi,hj,rfl⟩ := (h _).mp hz
      exact ⟨_,(k _).mpr ⟨_,_,hj,hi,rfl⟩,i,j,rfl,rfl⟩
    · rintro _ _ _ _ _ _ ⟨i,j,rfl,e⟩ ⟨w,t,rfl,e'⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans e')
      rfl
  rw [← count_prod hp,← count_prod hq]
  exact (number_eq (finite_prod a.finite b.finite hp) (finite_prod b.finite a.finite hq)).mp
    (antisymm (le hp hq) (le hq hp))

theorem times_assoc (a b c : N V) : (a*b)*c = a*(b*c) := by
  obtain ⟨p,hp⟩ := V.cartesian a.val b.val
  obtain ⟨q,hq⟩ := V.cartesian b.val c.val
  obtain ⟨u,hu⟩ := V.cartesian p c.val
  obtain ⟨v,hv⟩ := V.cartesian a.val q
  have fp := finite_prod a.finite b.finite hp
  have fq := finite_prod b.finite c.finite hq
  have eu := prod_count fp c.finite hu
  have ev := prod_count a.finite fq hv
  rw [count_prod hp,number_val] at eu
  rw [count_prod hq,number_val] at ev
  rw [← eu,← ev]
  apply (number_eq (finite_prod fp c.finite hu) (finite_prod a.finite fq hv)).mp
  obtain ⟨R,t⟩ := V.relate u v (V.env p) (fun s => ∃ x y z l r, s 0 = V.ordered l z ∧
    l = V.ordered x y ∧ s 1 = V.ordered x r ∧ r = V.ordered y z) (by sets16410)
  change V.Rel u v R (fun w d => ∃ x y z l r, w = V.ordered l z ∧
    l = V.ordered x y ∧ d = V.ordered x r ∧ r = V.ordered y z) at t
  obtain ⟨f,m,h⟩ := select t (by
    intro w hw
    obtain ⟨l,z,lp,zc,rfl⟩ := (hu _).mp hw
    obtain ⟨x,y,xa,yb,rfl⟩ := (hp _).mp lp
    exact ⟨_,(hv _).mpr ⟨_,_,xa,(hq _).mpr ⟨_,_,yb,zc,rfl⟩,rfl⟩,x,y,z,_,_,rfl,rfl,rfl,rfl⟩)
  have read (w) (hw : V.mem w u) : ∃ x y z, w = V.ordered (V.ordered x y) z ∧
      V.app f w = V.ordered x (V.ordered y z) := by
    obtain ⟨x,y,z,l,r,e,rfl,t,rfl⟩ := h _ hw
    exact ⟨x,y,z,e,t⟩
  refine ⟨f,m,?_,?_⟩
  · intro w d hw hd eq
    obtain ⟨x,y,z,rfl,e⟩ := read w hw
    obtain ⟨i,j,k,rfl,r⟩ := read d hd
    obtain ⟨rfl,s⟩ := ordered_inj (M := V) (e.symm.trans (eq.trans r))
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) s
    rfl
  · intro d hd
    obtain ⟨x,r,xa,rq,rfl⟩ := (hv _).mp hd
    obtain ⟨y,z,yb,zc,rfl⟩ := (hq _).mp rq
    have hw := (hu _).mpr ⟨_,_,(hp _).mpr ⟨_,_,xa,yb,rfl⟩,zc,rfl⟩
    refine ⟨_,hw,?_⟩
    obtain ⟨i,j,k,e,r⟩ := read _ hw
    obtain ⟨t,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    exact r

theorem times_zero (a : N V) : a * 0 = 0 := by
  have t : V.Product a.val V.empty V.empty := fun z =>
    iff_of_false (V.laws.empty_spec z) fun ⟨_,_,_,m,_⟩ => V.laws.empty_spec _ m
  exact (count_prod (A := a) (B := 0) t).symm.trans (number_zero V)

theorem times_one (a : N V) : 1 * a = a :=
  N.ext ((mul_iff (A := 1) (B := a)).mp (Extension.unit_times (V := V) a.num)).symm

theorem times_lt (h : A < B) (pos : 0 < C) : A*C < B*C := by
  obtain ⟨p,hp⟩ := V.cartesian A.val C.val
  obtain ⟨q,hq⟩ := V.cartesian B.val C.val
  obtain ⟨i,hi⟩ := inhabited_of_ne (V := V) (N.pos.mp pos)
  have sub : V.sub p q := by
    intro z hz
    obtain ⟨x,y,xa,yc,rfl⟩ := (hp _).mp hz
    exact (hq _).mpr ⟨_,_,N.sub.mp h.le _ xa,yc,rfl⟩
  rw [← count_prod hp,← count_prod hq]
  apply strict_subset (finite_prod B.finite C.finite hq) sub ((hq _).mpr ⟨_,_,N.lt.mp h,hi,rfl⟩)
  intro k
  obtain ⟨x,y,xa,_,e⟩ := (hp _).mp k
  exact not_self V _ ((ordered_inj (M := V) e).1.symm ▸ xa)

theorem times_iff (pos : 0 < C) : A*C < B*C ↔ A < B := by
  refine ⟨fun h => lt_of_not_ge fun l => ?_,fun h => times_lt h pos⟩
  rcases l.eq_or_lt with e|l
  · subst B
    exact h.false
  · exact (times_lt l pos).not_ge h.le

theorem times_pos (a : 0 < A) (b : 0 < B) : 0 < A*B := by
  rw [times_comm]
  have t := times_lt b a
  rwa [times_comm 0,times_zero] at t

end
end IU11121.ProductSpace
