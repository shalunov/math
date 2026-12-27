import IU11122SignedRat

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

/-- Literal graph for the two rational branches of φ. -/
def Rise (V : ZFCModel.{0}) (s u : V.obj) :=
  ∃ a b : N V, 0 < b ∧
    ((s = plusQ a b ∧ u = highQ a b) ∨
      (0 < a ∧ s = minusQ a b ∧ u = lowQ a b))

theorem rise_plus (a : N V) (hb : 0 < B) : Rise V (plusQ a B) (highQ a B) :=
  ⟨a,B,hb,.inl ⟨rfl,rfl⟩⟩
theorem rise_minus (ha : 0 < A) (hb : 0 < B) : Rise V (minusQ A B) (lowQ A B) :=
  ⟨A,B,hb,.inr ⟨ha,rfl,rfl⟩⟩

theorem Rise.valid (h : Rise V s u) : SignedQ V s ∧ Interior V u := by
  obtain ⟨a,b,hb,⟨rfl,rfl⟩|⟨ha,rfl,rfl⟩⟩ := h
  · exact ⟨sign_plus _ hb,high_in _ hb⟩
  · exact ⟨sign_minus ha hb,low_in _ hb⟩

theorem SignedQ.rise (h : SignedQ V s) : ∃ u, Rise V s u := by
  obtain ⟨a,b,hb,rfl|⟨ha,rfl⟩⟩ := h
  · exact ⟨_,rise_plus a hb⟩
  · exact ⟨_,rise_minus ha hb⟩

theorem high_high (hb : 0 < B) (hd : 0 < D) :
    RatLT V.toSets (highQ A B) (highQ C D) ↔ A*D < C*B := by
  unfold highQ
  rw [frac_lt (pos_den _ hb) (pos_den _ hd)]
  let base := (1+1)*(B*D+A*D+B*C+A*C+A*C)
  have l : (B+A+A)*denomQ C D = base + A*D*(1+1) := by unfold base denomQ; ring
  have r : (D+C+C)*denomQ A B = base + C*B*(1+1) := by unfold base denomQ; ring
  rw [l,r,add_lt_add_iff_left,times_iff (double_pos N.one_pos)]

theorem low_low (hb : 0 < B) (hd : 0 < D) :
    RatLT V.toSets (lowQ A B) (lowQ C D) ↔ C*B < A*D := by
  unfold lowQ
  rw [frac_lt (pos_den _ hb) (pos_den _ hd)]
  have l : B*denomQ C D = (B*D+C*B)*(1+1) := by unfold denomQ; ring
  have r : D*denomQ A B = (B*D+A*D)*(1+1) := by unfold denomQ; ring
  rw [l,r,times_iff (double_pos N.one_pos),add_lt_add_iff_left]

theorem low_high (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (c : N V) :
    RatLT V.toSets (lowQ A B) (highQ c D) := by
  apply (frac_lt (pos_den _ hb) (pos_den _ hd)).mpr
  have lt := times_lt (plus_incr B ha) (pos_den c hd)
  have eq : (B+A)*denomQ c D = (D+c)*denomQ A B := by unfold denomQ; ring
  rw [eq] at lt
  exact lt.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (N.nonneg c))
    (N.nonneg _))

theorem rat_irrefl (pq : PosRat V.toSets q) : ¬ RatLT V.toSets q q := by
  obtain ⟨a,b,_,hb,rfl⟩ := read_pos pq
  exact fun l => lt_irrefl _ ((frac_lt hb hb).mp l)

theorem rise_order (hs : Rise V s u) (ht : Rise V t v) :
    SignedLT V s t ↔ RatLT V.toSets u v := by
  obtain ⟨a,b,hb,⟨rfl,rfl⟩|⟨ha,rfl,rfl⟩⟩ := hs <;>
    obtain ⟨c,d,hd,⟨rfl,rfl⟩|⟨hc,rfl,rfl⟩⟩ := ht
  · exact (lt_pp hb hd).trans (high_high hb hd).symm
  · exact iff_of_false (not_lt_pm a b c d) (fun l =>
      rat_irrefl (high_in a hb).1 (rate_trans (high_in a hb).1 (low_in c hd).1
        (high_in a hb).1 l (low_high hc hd hb a)))
  · exact iff_of_true (lt_mp a b c d) (low_high ha hb hd c)
  · exact (lt_mm hb hd).trans (low_low hb hd).symm

/-- Saturate the image under duplicate positive ratio representations. -/
def SameRatio (V : ZFCModel.{0}) (u q : V.obj) :=
  PosRat V.toSets q ∧ ∀ r, PosRat V.toSets r →
    (RatLT V.toSets u r ↔ RatLT V.toSets q r) ∧
    (RatLT V.toSets r u ↔ RatLT V.toSets r q)

def Bridge (V : ZFCModel.{0}) (s q : V.obj) :=
  ∃ u, Rise V s u ∧ SameRatio V u q

theorem Rise.bridge (h : Rise V s u) : Bridge V s u :=
  ⟨u,h,h.valid.2.1,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem Bridge.valid (h : Bridge V s q) : SignedQ V s ∧ Interior V q := by
  obtain ⟨u,rise,pq,eq⟩ := h
  exact ⟨rise.valid.1,pq,((eq _ (positive N.one_pos N.one_pos)).1).mp rise.valid.2.2⟩

theorem bridge_order (hs : Bridge V s q) (ht : Bridge V t r) :
    SignedLT V s t ↔ RatLT V.toSets q r := by
  obtain ⟨u,l,pq,e⟩ := hs
  obtain ⟨v,k,_,f⟩ := ht
  exact (rise_order l k).trans (((e v k.valid.2.1).1).trans (f q pq).2)

end
end IU11122
