import IU11121Fractions
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D : N V}

def Low (V : ZFCModel.{0}) (a b q : V.obj) :=
  PosRat V.toSets q ∧ RatLT V.toSets q (V.ordered a b)

theorem dLow (V : ZFCModel.{0}) (a b q : Nat) :
    V.D (fun s => Low V (s a) (s b) (s q)) := by
  unfold Low PosRat RatLT Ratio
  cellCode V <;> exact 0

def Weight (a b : N V) (x : V.obj) := ∀ q, V.mem q x ↔ Low V a.val b.val q

theorem low_sub (hp : V.Product V.omega V.omega p) (h : Weight A B x) : V.sub x p := by
  intro q m
  obtain ⟨a,b,⟨an,bn,_,e⟩,_⟩ := ((h _).mp m).1
  exact (hp q).mpr ⟨_,_,an,bn,e⟩

theorem low_set (a b : N V) : ∃ x, Weight a b x := by
  obtain ⟨p,hp⟩ := V.cartesian V.omega V.omega
  obtain ⟨t,ht⟩ := V.cut p (push a.val (V.env b.val)) (fun s => Low V (s 1) (s 2) (s 0))
    (dLow V 1 2 0)
  refine ⟨t,fun q => (ht q).trans (and_iff_right_of_imp ?_)⟩
  intro h
  obtain ⟨i,k,⟨ni,nk,_,e⟩,_⟩ := h.1
  exact (hp _).mpr ⟨_,_,ni,nk,e⟩

theorem weight_unique (h : Weight A B x) (k : Weight A B y) : x = y :=
  V.laws.ext _ _ fun q => (h q).trans (k q).symm

theorem weight_zero (hb : 0 < B) (h : Weight 0 B x) : x = V.empty := by
  apply V.laws.ext
  intro q
  refine iff_of_false (fun m => ?_) (V.laws.empty_spec _)
  obtain ⟨p,l⟩ := (h q).mp m
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
  have t := (frac_lt (A := a) (C := 0) bp hb).mp l
  rw [zero_mul] at t
  exact t.not_ge (N.nonneg _)

theorem weight_pos (ha : 0 < A) (hb : 0 < B) (h : Weight A B x) : x ≠ V.empty := by
  intro e
  have t := (h (frac A (B+1))).mpr ⟨positive ha (add_pos hb N.one_pos),
    (frac_lt (A := A) (C := A) (add_pos hb N.one_pos) hb).mpr
    (mul_lt_mul_of_pos_left (plus_incr _ N.one_pos) ha)⟩
  exact V.laws.empty_spec _ (e ▸ t)

theorem weight_unit (hb : 0 < B) (h : Weight B B x) : UnitOne V.toSets x := by
  intro q
  apply (h q).trans
  refine and_congr_right fun p => ?_
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
  change RatLT _ (frac a b) (frac B B) ↔ RatLT _ (frac a b) (frac 1 1)
  rw [frac_lt bp hb,frac_lt bp N.one_pos,mul_comm B b,times_iff hb,mul_one,one_mul]

theorem weight_cut (hb : 0 < B) (h : Weight A B x) : Cut V.toSets x := by
  refine ⟨⟨frac (A+1) B,positive ((N.nonneg _).trans_lt (plus_incr _ N.one_pos)) hb,?_⟩,?_,?_⟩
  · intro m
    exact (times_lt (plus_incr A N.one_pos) hb).not_gt
      ((frac_lt (A := A+1) (C := A) hb hb).mp ((h _).mp m).2)
  · intro q m
    obtain ⟨p,l⟩ := (h _).mp m
    refine ⟨p,?_⟩
    obtain ⟨a,b,ap,bp,rfl⟩ := read_pos p
    have t := between_frac ((frac_lt (A := a) (C := A) bp hb).mp l)
    have hp := add_pos bp hb
    exact ⟨_,(h _).mpr ⟨positive (add_pos_of_pos_of_nonneg ap (N.nonneg A)) hp,
      (frac_lt (A := a+A) (C := A) hp hb).mpr t.2⟩,(frac_lt bp hp).mpr t.1⟩
  · intro q r p m l
    obtain ⟨s,k⟩ := (h r).mp m
    obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
    obtain ⟨c,d,_,dp,rfl⟩ := read_pos s
    exact (h _).mpr ⟨p,(frac_lt (A := a) (C := A) bp hb).mpr
      (cross_trans dp ((frac_lt bp dp).mp l) ((frac_lt (A := c) (C := A) dp hb).mp k))⟩

end
end IU11121.ProductSpace

