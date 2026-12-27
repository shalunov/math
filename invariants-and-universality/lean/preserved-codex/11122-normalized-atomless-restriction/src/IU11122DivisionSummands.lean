import IU11122DivisionUnit

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- Enlarge a permitted summand to an actual member. For the virtual
zero choose any member of the nonempty cut. -/
theorem actual_summand (cx : Cut V.toSets x) (nx : x ≠ V.empty)
    (hp : V.mem p x ∨ p = V.ordered V.empty V.one) :
    ∃ i j a b : N V, 0 < j ∧ p = frac i j ∧ 0 < b ∧ V.mem (frac a b) x ∧ i*b ≤ a*j := by
  rcases hp with hp|hp
  · obtain ⟨i,j,_,pj,rfl⟩ := read_pos (cx.2.1 _ hp).1
    exact ⟨i,j,i,j,pj,rfl,pj,hp,le_rfl⟩
  obtain ⟨t,mt⟩ := inhabited_of_ne (V := V) nx
  obtain ⟨a,b,_,pb,rfl⟩ := read_pos (cx.2.1 _ mt).1
  exact ⟨0,1,a,b,N.one_pos,hp,pb,mt,by rw [zero_mul]; exact N.nonneg _⟩

/-- Reformulate the sum test with actual positive summands, eliminating
the two virtual-zero alternatives by monotonicity of rational addition. -/
theorem actual_plus_iff (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (nx : x ≠ V.empty) (ny : y ≠ V.empty) (pd : 0 < D) :
    PlusWitness V x y (frac A D) ↔
      ∃ a b c d : N V, 0 < b ∧ 0 < d ∧ V.mem (frac a b) x ∧ V.mem (frac c d) y ∧
        A*(b*d) < (a*d+c*b)*D := by
  constructor
  · rintro ⟨p,q,t,hp,hq,s,l⟩
    obtain ⟨i,j,a,b,pj,rfl,pb,ma,le⟩ := actual_summand cx nx hp
    obtain ⟨k,f,c,d,pf,rfl,pe,mc,le'⟩ := actual_summand cy ny hq
    obtain rfl := (frac_sum pj pf).mp s
    have lt := (frac_lt pd (times_pos pj pf)).mp l
    refine ⟨a,b,c,d,pb,pe,ma,mc,?_⟩
    apply (times_iff (times_pos pj pf)).mp
    calc
      _ = A*(j*f)*(b*d) := by ring
      _ < (i*f+k*j)*D*(b*d) := times_lt lt (times_pos pb pe)
      _ = (i*b*(f*d)+k*d*(j*b))*D := by ring
      _ ≤ (a*j*(f*d)+c*f*(j*b))*D := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right le (N.nonneg _))
          (mul_le_mul_of_nonneg_right le' (N.nonneg _))) pd.le
      _ = _ := by ring
  rintro ⟨a,b,c,d,pb,pe,ma,mc,lt⟩
  exact ⟨_,_,_,.inl ma,.inl mc,(frac_sum pb pe).mpr rfl,
    (frac_lt pd (times_pos pb pe)).mpr lt⟩

/-- Two quotient members can be multiplied back into their original
cuts using one and the same positive upper bound for m. -/
theorem common_multiplier (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (du : CutDivision V m x u) (dv : CutDivision V m y v)
    (pa : 0 < A) (pd : 0 < D) (pe : 0 < E) (ph : 0 < H)
    (mu : V.mem (frac A D) u) (mv : V.mem (frac E H) v) :
    ∃ i j : N V, 0 < i ∧ 0 < j ∧ ¬ V.mem (frac i j) m ∧
      V.mem (frac (A*i) (D*j)) x ∧ V.mem (frac (E*i) (H*j)) y := by
  obtain ⟨i,j,pi,pj,no,hx⟩ := (division_frac du pa pd).mp mu
  obtain ⟨k,l,pk,pl,no',hy⟩ := (division_frac dv pe ph).mp mv
  rcases le_total (i*l) (k*j) with le|le
  · exact ⟨_,_,pi,pj,no,hx,division_shrink cy pe ph pi pj pl le hy⟩
  exact ⟨_,_,pk,pl,no',division_shrink cx pa pd pk pl pj le hx,hy⟩

end
end IU11122
