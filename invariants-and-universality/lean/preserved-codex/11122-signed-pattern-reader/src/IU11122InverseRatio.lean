import IU11122SignedOrder

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

theorem double_ratio (ha : 0 < A) (hb : 0 < B) :
    SameRatio V (frac (A+A) (B+B)) (frac A B) := by
  refine ⟨positive ha hb,?_⟩
  intro r hr
  obtain ⟨m,n,_,hn,rfl⟩ := read_pos hr
  have k := double_pos hb
  have a : A+A = A*(1+1) := by ring
  have b : B+B = B*(1+1) := by ring
  rw [frac_lt k hn,frac_lt hb hn,frac_lt hn k,frac_lt hn hb,a,b]
  rw [mul_right_comm A (1+1) n,← mul_assoc m B]
  exact ⟨times_iff (double_pos N.one_pos),times_iff (double_pos N.one_pos)⟩

/-- For u=A/(A+C), the nonnegative inverse is (A-C)/(2C).
The equality A=C gives the single zero value. -/
theorem inverse_plus (hc : 0 < C) (k : N V) :
    Bridge V (plusQ k (C+C)) (frac (C+k) ((C+k)+C)) := by
  refine ⟨_,rise_plus k (double_pos hc),?_⟩
  have ha := add_pos_of_pos_of_nonneg hc (N.nonneg k)
  have e : highQ k (C+C) = frac ((C+k)+(C+k)) (((C+k)+C)+((C+k)+C)) := by
    unfold highQ denomQ
    congr 1 <;> ring
  rw [e]
  exact double_ratio ha (add_pos ha hc)

/-- For u=A/(A+C) with A<C, the negative inverse has
magnitude (C-A)/(2A). Both denominators are positive inside (0,1). -/
theorem inverse_minus (ha : 0 < A) (hk : 0 < K) :
    Bridge V (minusQ K (A+A)) (frac A (A+(A+K))) := by
  refine ⟨_,rise_minus hk (double_pos ha),?_⟩
  have e : lowQ K (A+A) = frac (A+A) ((A+(A+K))+(A+(A+K))) := by
    unfold lowQ denomQ
    congr 1
    ring
  rw [e]
  exact double_ratio ha (add_pos ha (add_pos ha hk))

theorem inverse_ratio (h : Interior V q) : ∃ s, Bridge V s q := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos h.1
  have lt := ((inside_frac hb).mp h).2
  obtain ⟨c,rfl⟩ := gap lt.le
  have hc : 0 < c := (N.nonneg c).lt_of_ne fun e => by
    rw [← e,add_zero] at lt
    exact lt_irrefl _ lt
  rcases le_or_gt c a with le|gt
  · obtain ⟨k,rfl⟩ := gap le
    exact ⟨_,inverse_plus hc k⟩
  obtain ⟨k,rfl⟩ := gap gt.le
  have hk : 0 < k := (N.nonneg k).lt_of_ne fun e => by
    rw [← e,add_zero] at gt
    exact lt_irrefl _ gt
  exact ⟨_,inverse_minus ha hk⟩

theorem signed_irr (h : SignedQ V s) : ¬ SignedLT V s s := by
  obtain ⟨_,l⟩ := h.rise
  exact fun k => rat_irrefl l.valid.2.1 ((rise_order l l).mp k)

theorem signed_cross (cut : SignedCut V x) (m : V.mem s x) (nt : SignedQ V t)
    (n : ¬ V.mem t x) : SignedLT V s t := by
  obtain ⟨ps,w,mw,lt⟩ := cut.2.2.1 _ m
  obtain ⟨_,rs⟩ := ps.rise
  obtain ⟨_,rt⟩ := nt.rise
  obtain ⟨_,rw⟩ := (cut.2.2.1 _ mw).1.rise
  have nlt : ¬ SignedLT V t w := fun l => n (cut.2.2.2 t w nt mw l)
  apply (rise_order rs rt).mpr
  replace lt := (rise_order rs rw).mp lt
  replace nlt := mt (rise_order rt rw).mpr nlt
  obtain ⟨a,b,_,hb,es⟩ := read_pos rs.valid.2.1
  obtain ⟨c,d,_,hd,et⟩ := read_pos rt.valid.2.1
  obtain ⟨k,l,_,hl,ew⟩ := read_pos rw.valid.2.1
  rw [es,ew,frac_lt hb hl] at lt
  rw [et,ew,frac_lt hd hl] at nlt
  rw [es,et,frac_lt hb hd]
  apply (times_iff hl).mp
  calc
    _ = a*l*d := by ring
    _ < k*b*d := times_lt lt hd
    _ = k*d*b := by ring
    _ ≤ c*l*b := mul_le_mul_of_nonneg_right (le_of_not_gt nlt) (N.nonneg _)
    _ = _ := by ring

theorem signed_saturated (cut : SignedCut V x) (hs : Bridge V s q) (ht : Bridge V t q) :
    V.mem s x ↔ V.mem t x := by
  have irr := rat_irrefl hs.valid.2.1
  exact ⟨fun m => Classical.byContradiction fun n =>
    irr ((bridge_order hs ht).mp (signed_cross cut m ht.valid.1 n)),
    fun m => Classical.byContradiction fun n =>
    irr ((bridge_order ht hs).mp (signed_cross cut m hs.valid.1 n))⟩

theorem image_saturated (cut : Cut V.toSets y) (hq : Bridge V s q) (hr : Bridge V s r) :
    V.mem q y ↔ V.mem r y := by
  have cross {a b} (p : PosRat V.toSets a) (p' : PosRat V.toSets b)
      (m : V.mem a y) (n : ¬ V.mem b y) : RatLT V.toSets a b := by
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos p
    obtain ⟨k,l,hk,hl,rfl⟩ := read_pos p'
    exact (frac_lt hj hl).mpr (strict_cross cut hj hl m n hk)
  have irr := signed_irr hq.valid.1
  exact ⟨fun m => Classical.byContradiction fun n =>
    irr ((bridge_order hq hr).mpr (cross hq.valid.2.1 hr.valid.2.1 m n)),
    fun m => Classical.byContradiction fun n =>
    irr ((bridge_order hr hq).mpr (cross hr.valid.2.1 hq.valid.2.1 m n))⟩

end
end IU11122
