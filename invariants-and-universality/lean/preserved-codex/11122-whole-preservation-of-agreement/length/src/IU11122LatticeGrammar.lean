import IU11122SignedLattice

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def RawTick (V : ZFCModel.{0}) (a b d q : V.obj) :=
  ∃ k, V.mem k V.omega ∧
    ((NatAdd V.toSets b k a ∧ q = V.ordered V.empty (V.ordered k d)) ∨
      (k ≠ V.empty ∧ NatAdd V.toSets a k b ∧ q = V.ordered V.one (V.ordered k d)))

theorem dRawTick (V : ZFCModel.{0}) (a b d q : Nat) :
    V.D (fun z => RawTick V (z a) (z b) (z d) (z q)) := by
  unfold RawTick
  repeat' first | apply liftNatAdd | apply D.some | apply D.either | apply D.both |
    apply D.neg | apply lifteq | apply liftatom | apply tIndex | apply tEmpty |
    apply tOrdered | apply tOmega | apply tOne

theorem raw_tick_iff : RawTick V A.val B.val D.val q ↔ Tick A B D q := by
  constructor
  · rintro ⟨k,mk,⟨ad,r⟩|⟨pk,ad,r⟩⟩
    · exact .inl ⟨⟨k,mk⟩,N.ext ((add_iff (A := B) (B := ⟨k,mk⟩)).mp ad).symm,r⟩
    exact .inr ⟨⟨k,mk⟩,N.pos.mpr pk,N.ext ((add_iff (A := A) (B := ⟨k,mk⟩)).mp ad).symm,r⟩
  rintro (⟨k,ad,r⟩|⟨k,pk,ad,r⟩)
  · exact ⟨k.val,k.num,.inl ⟨add_iff.mpr (congrArg N.val ad.symm),r⟩⟩
  exact ⟨k.val,k.num,.inr ⟨N.pos.mp pk,add_iff.mpr (congrArg N.val ad.symm),r⟩⟩

def BoxBand (B : N V) (y : V.obj) :=
  V.mem (minusQ B 1) y ∧ ¬ V.mem (plusQ B 1) y

theorem tick_left_edge (hb : 0 < B) (hd : 0 < D) :
    BoxTick B D 0 (minusQ (B*D) D) :=
  .inr ⟨_,times_pos hb hd,zero_add _,rfl⟩

theorem tick_right_edge (B D : N V) :
    BoxTick B D (B*D+B*D) (plusQ (B*D) D) :=
  .inl ⟨_,rfl,rfl⟩

theorem band_edges (hb : 0 < B) (hd : 0 < D) (cy : SignedCut V y) (inside : BoxBand B y) :
    V.mem (minusQ (B*D) D) y ∧ ¬ V.mem (plusQ (B*D) D) y := by
  constructor
  · refine tick_down cy (sign_minus (times_pos hb hd) hd) (sign_minus hb N.one_pos) ?_ inside.1
    intro lt
    have h := (lt_mm N.one_pos hd).mp (lessQ_iff.mp lt).2.2
    rw [mul_one] at h
    exact lt_irrefl _ h
  intro m
  apply inside.2
  refine tick_down cy (sign_plus _ N.one_pos) (sign_plus _ hd) ?_ m
  rw [lessQ_pp hd N.one_pos,mul_one]
  exact lt_irrefl _

/-- Internal natural search from -B to B. A point exactly on a grid
boundary uses the interval immediately to its left. -/
theorem box_location (cy : SignedCut V y) (hb : 0 < B) (hd : 0 < D)
    (inside : BoxBand B y) :
    ∃ a : N V, a < B*D+B*D ∧ ∃ l r, BoxTick B D a l ∧ BoxTick B D (a+1) r ∧
      V.mem l y ∧ ¬ V.mem r y := by
  obtain ⟨first,last⟩ := band_edges hb hd cy inside
  let U := B*D+B*D
  obtain ⟨s,hs⟩ := V.cut U.val (push (B*D).val (push D.val (V.env y)))
    (fun z => ∃ q, RawTick V (z 0) (z 1) (z 2) q ∧ V.mem q (z 3))
    (by apply ZFCModel.D.some; exact (dRawTick V 1 2 3 0).both (ZFCModel.D.atom V 0 4))
  have zero : V.mem (0 : N V).val U.val := N.lt.mp (double_pos (times_pos hb hd))
  obtain ⟨a,ma,sel,top⟩ := bounded_last V s U.num
    ⟨_,zero,(hs _).mpr ⟨zero,_,raw_tick_iff.mpr (tick_left_edge hb hd),first⟩⟩
  let i : N V := ⟨a,V.omega_ord.1 _ U.num _ ma⟩
  have lt : i < U := N.lt.mpr ma
  obtain ⟨_,l,tl,yl⟩ := (hs _).mp sel
  obtain ⟨r,tr⟩ := tick_exists (i+1) (B*D) D
  refine ⟨i,lt,l,r,(raw_tick_iff (A := i) (B := B*D) (D := D)).mp tl,tr,yl,?_⟩
  intro yr
  rcases (step_le.mpr lt).eq_or_lt with eq|lt'
  · rw [eq] at tr
    exact last (tick_unique tr (tick_right_edge B D) ▸ yr)
  have small := N.lt.mp lt'
  exact top _ small ((hs _).mpr ⟨small,_,raw_tick_iff.mpr tr,yr⟩)
    (N.lt.mp (plus_incr i N.one_pos))

end
end IU11122
