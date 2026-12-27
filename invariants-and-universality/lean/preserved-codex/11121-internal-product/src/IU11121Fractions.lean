import IU11121Ordered
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F : N V}

def frac (a b : N V) := V.ordered a.val b.val

theorem ratio (a : N V) (h : 0 < B) : Ratio V.toSets (frac a B) a.val B.val :=
  ⟨a.num,B.num,N.pos.mp h,rfl⟩

theorem positive (a : 0 < A) (b : 0 < B) : PosRat V.toSets (frac A B) :=
  ⟨_,_,ratio _ b,N.pos.mp a⟩

theorem read_pos : PosRat V.toSets q → ∃ a b : N V, 0 < a ∧ 0 < b ∧ q = frac a b := by
  rintro ⟨a,b,⟨an,bn,bp,rfl⟩,ap⟩
  exact ⟨⟨a,an⟩,⟨b,bn⟩,N.pos.mpr ap,N.pos.mpr bp,rfl⟩

theorem decompose (r : Ratio V.toSets (frac A B) a b) : A.val = a ∧ B.val = b :=
  ordered_inj (M := V) r.2.2.2

theorem frac_lt (hb : 0 < B) (hd : 0 < D) :
    RatLT V.toSets (frac A B) (frac C D) ↔ A*D < C*B := by
  constructor
  · rintro ⟨a,b,c,d,l,m,t,r,al,cm,h⟩
    obtain ⟨rfl,rfl⟩ := decompose t
    obtain ⟨rfl,rfl⟩ := decompose r
    rw [mul_iff.mp al,mul_iff.mp cm] at h
    exact N.lt.mpr h
  · exact fun h => ⟨_,_,_,_,_,_,ratio _ hb,ratio _ hd,mul_iff.mpr rfl,mul_iff.mpr rfl,N.lt.mp h⟩

theorem frac_sum (hb : 0 < B) (hd : 0 < D) :
    RatSum V.toSets (frac A B) (frac C D) s ↔ s = frac (A*D+C*B) (B*D) := by
  constructor
  · rintro ⟨a,b,c,d,l,m,t,v,r,h,al,cm,p,k,e⟩
    obtain ⟨rfl,rfl⟩ := decompose r
    obtain ⟨rfl,rfl⟩ := decompose h
    obtain rfl := mul_iff.mp al
    obtain rfl := mul_iff.mp cm
    obtain rfl := add_iff.mp p
    obtain rfl := mul_iff.mp k
    exact e.2.2.2
  · rintro rfl
    exact ⟨_,_,_,_,_,_,_,_,ratio _ hb,ratio _ hd,mul_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr rfl,
      mul_iff.mpr rfl,ratio _ (times_pos hb hd)⟩

theorem cross_trans (hd : 0 < D) (h : A*D < C*B) (l : C*F < E*D) : A*F < E*B := by
  have hb : 0 < B := (N.nonneg _).lt_of_ne fun e => by
    rw [← e,mul_zero] at h
    exact h.not_ge (N.nonneg _)
  have hf : 0 ≤ F := N.nonneg _
  apply (times_iff hd).mp
  calc
    _ = A*D*F := by ring
    _ ≤ C*B*F := mul_le_mul_of_nonneg_right h.le hf
    _ = C*F*B := by ring
    _ < E*D*B := times_lt l hb
    _ = _ := by ring

theorem between_frac (h : A*D < C*B) : A*(B+D) < (A+C)*B ∧ (A+C)*D < C*(B+D) := by
  rw [mul_add,add_mul,add_mul,mul_add]
  exact ⟨add_lt_add_right h _,add_lt_add_left h _⟩

end
end IU11121.ProductSpace

