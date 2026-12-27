import IU11122TransitionTicks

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

theorem internal_transition (cx : SignedCut V x) (cy : SignedCut V y)
    (strict : ¬V.sub y x) : ∃ A B D : N V, 0 < D ∧
      ∃ l r, Tick A B D l ∧ Tick (A+1) B D r ∧ ¬V.mem l x ∧ V.mem r y := by
  obtain ⟨p,q,lt,np,mq⟩ := gap_bands cy strict
  obtain ⟨a,b,d,hd,tp⟩ := tick_of_signed (lessQ_iff.mp lt).1
  obtain ⟨e,f,g,hg,tq⟩ := tick_of_signed (lessQ_iff.mp lt).2.1
  have u := (tick_lt hd hg tp tq).mp lt
  obtain ⟨l,tl⟩ := tick_exists (a*g) (b*g) (d*g)
  obtain ⟨r,tr⟩ := tick_exists (a*g+1) (b*g) (d*g)
  have dd := times_pos hd hg
  refine ⟨_,_,_,dd,_,_,tl,tr,fun m => np (tick_down cx (tick_signed hd tp)
    (tick_signed dd tl) ?_ m),tick_down cy (tick_signed dd tr) (tick_signed hg tq) ?_ mq⟩
  · rw [tick_lt dd hd tl tp]
    exact fun h => h.ne (by ring)
  rw [tick_lt hg dd tq tr]
  apply not_lt_of_ge
  convert mul_le_mul_of_nonneg_right (step_le.mpr u) hg.le using 1 <;> ring

theorem stair_exists (A B D : N V) (sq : SignedQ V q) :
    ∃ u v, Stair A B D q (V.ordered u v) := by
  obtain ⟨r,h⟩ := sq.rise
  obtain ⟨i,j,_,hj,rfl⟩ := read_pos h.valid.2.1
  obtain ⟨k,eq⟩ := gap ((inside_frac hj).mp h.valid.2).2.le
  obtain ⟨u,hu⟩ := tick_exists (A*j+i) (B*j) (D*j)
  obtain ⟨v,hv⟩ := tick_exists (A*j+k) (B*j) (D*j)
  exact ⟨_,_,_,_,_,hj,eq,h,_,_,rfl,hu,hv⟩

theorem stair_range (hd : 0 < D) (tl : Tick A B D l) (tr : Tick (A+1) B D r)
    (h : Stair A B D q (V.ordered u v)) :
    (LessQ V l u ∧ LessQ V u r) ∧ (LessQ V l v ∧ LessQ V v r) := by
  obtain ⟨i,j,k,hj,eq,rise,_,_,e,hu,hv⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  obtain ⟨hi,ij⟩ := (inside_frac hj).mp rise.valid.2
  have hk := (N.nonneg k).lt_of_ne (by intro f; rw [← f,add_zero] at eq; exact ij.ne eq)
  have kj : k < j := by rw [← eq,add_comm]; exact plus_incr _ hi
  exact ⟨stair_band hd hj hi ij tl tr hu,stair_band hd hj hk kj tl tr hv⟩

theorem stair_nested (hd : 0 < D) (lt : LessQ V q r)
    (x : Stair A B D q (V.ordered u v)) (y : Stair A B D r (V.ordered s t)) :
    LessQ V u s ∧ LessQ V t v := by
  obtain ⟨i,j,k,hj,eq,rq,_,_,a,hu,hv⟩ := x
  obtain ⟨b,c,d,hc,ec,rr,_,_,e,hs,ht⟩ := y
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  have less := (frac_lt (A:=i) (C:=b) hj hc).mp ((rise_order rq rr).mp (lessQ_iff.mp lt).2.2)
  refine ⟨stair_order hd hj hc hu hs less,stair_order hd hc hj ht hv ?_⟩
  have eq' : i*c+k*c = b*j+d*j := by rw [← add_mul,← add_mul,eq,ec,mul_comm]
  exact lt_of_not_ge (fun h => (add_lt_add_of_lt_of_le less h).ne eq')

end
end IU11122
