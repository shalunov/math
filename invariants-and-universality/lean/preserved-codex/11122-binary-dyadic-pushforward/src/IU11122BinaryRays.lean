import IU11122BinaryBands

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

/-- A strict comparison checking both raw signed representatives. -/
def LessQ (V : ZFCModel.{0}) (p q : V.obj) :=
  ∃ u v, Rise V p u ∧ Rise V q v ∧ RatLT V.toSets u v

theorem dLessQ (V : ZFCModel.{0}) (p q : Nat) :
    V.D (fun z => LessQ V (z p) (z q)) := by
  unfold LessQ
  repeat' first | apply dRise | apply dLt | apply D.both | apply D.some

theorem lessQ_iff : LessQ V p q ↔ SignedQ V p ∧ SignedQ V q ∧ SignedLT V p q := by
  constructor
  · rintro ⟨_,_,h,k,l⟩
    exact ⟨h.valid.1,k.valid.1,(rise_order h k).mpr l⟩
  rintro ⟨hp,hq,l⟩
  obtain ⟨_,h⟩ := hp.rise
  obtain ⟨_,k⟩ := hq.rise
  exact ⟨_,_,h,k,(rise_order h k).mp l⟩

theorem lessQ_trans (h : LessQ V p q) (k : LessQ V q r) : LessQ V p r := by
  obtain ⟨_,_,a,b,l⟩ := h
  obtain ⟨_,_,c,d,t⟩ := k
  have u := (rise_order b d).mp ((rise_order c d).mpr t)
  exact ⟨_,_,a,d,rate_trans a.valid.2.1 b.valid.2.1 d.valid.2.1 l u⟩

theorem lessQ_between (h : LessQ V p q) : ∃ r, LessQ V p r ∧ LessQ V r q := by
  obtain ⟨u,v,a,b,l⟩ := h
  obtain ⟨t,pt,ut,tv⟩ := rate_between a.valid.2.1 b.valid.2.1 l
  obtain ⟨r,k⟩ := inverse_ratio (show Interior V t from ⟨pt,rate_trans pt b.valid.2.1
    (positive N.one_pos N.one_pos) tv b.valid.2.2⟩)
  exact ⟨r,lessQ_iff.mpr ⟨a.valid.1,k.valid.1,(bridge_order a.bridge k).mpr ut⟩,
    lessQ_iff.mpr ⟨k.valid.1,b.valid.1,(bridge_order k b.bridge).mpr tv⟩⟩

theorem lessQ_pp (hb : 0 < B₀) (hd : 0 < D₀) :
    LessQ V (plusQ A₀ B₀) (plusQ C₀ D₀) ↔ A₀*D₀ < C₀*B₀ :=
  lessQ_iff.trans ((and_iff_right (sign_plus _ hb)).trans
    ((and_iff_right (sign_plus _ hd)).trans (lt_pp hb hd)))

theorem lessQ_mono (hb : 0 < B₀) (hd : 0 < D₀) (le : A₀*D₀ ≤ C₀*B₀)
    (h : LessQ V p (plusQ A₀ B₀)) : LessQ V p (plusQ C₀ D₀) := by
  obtain ⟨a,b,pb,rfl|⟨pa,rfl⟩⟩ := (lessQ_iff.mp h).1
  · apply (lessQ_pp pb hd).mpr
    apply (times_iff hb).mp
    calc
      _ = a * B₀ * D₀ := by ring
      _ < A₀ * b * D₀ := times_lt ((lessQ_pp pb hb).mp h) hd
      _ = A₀ * D₀ * b := by ring
      _ ≤ C₀ * B₀ * b := mul_le_mul_of_nonneg_right le pb.le
      _ = _ := by ring
  exact lessQ_iff.mpr ⟨sign_minus pa pb,sign_plus _ hd,lt_mp _ _ _ _⟩

def Principal (V : ZFCModel.{0}) (r y : V.obj) :=
  ∀ q, V.mem q y ↔ LessQ V q r

theorem principal_unique (h : Principal V r y) (k : Principal V r x) : y = x :=
  V.laws.ext _ _ fun q => (h q).trans (k q).symm

theorem principal_zero (h : Principal V (plusQ 0 1) x) : ZeroCut V x :=
  fun q => (h q).trans (lessQ_iff.trans (and_congr Iff.rfl (and_iff_right (sign_plus _ N.one_pos))))

theorem principal_equal (hb : 0 < B₀) (hd : 0 < D₀) (e : A₀*D₀ = C₀*B₀)
    (h : Principal V (plusQ A₀ B₀) x) : Principal V (plusQ C₀ D₀) x :=
  fun q => (h q).trans ⟨lessQ_mono hb hd e.le,lessQ_mono hd hb e.ge⟩

def DyadHit (V : ZFCModel.{0}) (d f n p : V.obj) :=
  ∃ a w r t, V.atPair f n a ∧ V.atPair d n w ∧ r = V.ordered a w ∧
    t = V.ordered V.empty r ∧ LessQ V p t

theorem dDyadHit (V : ZFCModel.{0}) (d f n p : Nat) :
    V.D (fun z => DyadHit V (z d) (z f) (z n) (z p)) := by
  unfold DyadHit
  repeat' first | apply dLessQ | apply D.both | apply D.some | apply D.atPair |
    apply D.orderedEq | apply lifteq | apply tOrdered | apply tEmpty | apply tIndex

theorem hit_iff (hd : Dyadic V d) (hf : BinaryRun V x f) (n : N V) :
    DyadHit V d f n.val p ↔ LessQ V p (plusQ (digitNum hf n) (hd.width n)) := by
  constructor
  · rintro ⟨a,w,_,_,ea,ew,rfl,rfl,h⟩
    rw [← map_at hf.1 ea,← map_at hd.map ew] at h
    exact h
  exact fun h => ⟨_,_,_,_,(hf.1.2 _ n.num).2,(hd.map.2 _ n.num).2,rfl,rfl,h⟩

def BinaryLimit (V : ZFCModel.{0}) (d f y : V.obj) :=
  ∀ p, V.mem p y ↔ ∃ n, V.mem n V.omega ∧ DyadHit V d f n p

theorem dBinaryLimit (V : ZFCModel.{0}) (d f y : Nat) :
    V.D (fun z => BinaryLimit V (z d) (z f) (z y)) := by
  unfold BinaryLimit
  repeat' first | apply dDyadHit | apply D.both | apply D.some | apply D.every |
    apply D.iff | apply D.atom | apply liftatom | apply tOmega | apply tIndex

theorem binary_spec (hd : Dyadic V d) (hf : BinaryRun V x f) (lim : BinaryLimit V d f y) :
    V.mem p y ↔ ∃ n : N V, LessQ V p (plusQ (digitNum hf n) (hd.width n)) :=
  (lim p).trans ⟨fun ⟨n,m,h⟩ => ⟨⟨n,m⟩,(hit_iff hd hf ⟨n,m⟩).mp h⟩,
    fun ⟨n,h⟩ => ⟨_,n.num,(hit_iff hd hf n).mpr h⟩⟩

end
end IU11122
