import IU11121Lower
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F : N V}

theorem split_frac (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (hp : 0 < E) (hq : 0 < F)
    (l : E*D < (A+B)*F) :
    ∃ p q t, (PosRat V.toSets p ∧ RatLT V.toSets p (frac A D)) ∧
      (PosRat V.toSets q ∧ RatLT V.toSets q (frac B D)) ∧
      RatSum V.toSets p q t ∧ RatLT V.toSets (frac E F) t := by
  have m := between_frac l
  let z := E+(A+B)
  let w := F+D
  let k := w*(A+B)
  have hz : 0 < z := add_pos hp (add_pos ha hb)
  have hw : 0 < w := add_pos hq hd
  have hk : 0 < k := times_pos hw (add_pos ha hb)
  have low (r : N V) (hr : 0 < r) : RatLT V.toSets (frac (z*r) k) (frac r D) := by
    rw [frac_lt hk hd]
    calc
      _ = (z*D)*r := by ring
      _ < (A+B)*w*r := times_lt m.2 hr
      _ = r*k := by unfold k; ring
  refine ⟨_,_,_,⟨positive (times_pos hz ha) hk,low _ ha⟩,⟨positive (times_pos hz hb) hk,low _ hb⟩,
    (frac_sum hk hk).mpr rfl,?_⟩
  rw [frac_lt hq (times_pos hk hk)]
  calc
    _ = (E*w)*(A+B)*k := by unfold k; ring
    _ < (z*F)*(A+B)*k := times_lt (times_lt m.1 (add_pos ha hb)) hk
    _ = _ := by ring

theorem below_or_zero (ha : 0 < A) (hd : 0 < D) (w : Weight A D x)
    (m : V.mem p x ∨ p = V.ordered V.empty V.one) :
    ∃ i j : N V, 0 < j ∧ p = frac i j ∧ i*D < A*j := by
  rcases m with m|rfl
  · obtain ⟨r,t⟩ := (w _).mp m
    obtain ⟨i,j,_,jp,rfl⟩ := read_pos r
    exact ⟨i,j,jp,rfl,(frac_lt (A := i) (C := A) jp hd).mp t⟩
  · exact ⟨0,1,N.one_pos,rfl,by rwa [zero_mul,mul_one]⟩

theorem weight_add (hd : 0 < D) (wa : Weight A D x) (wb : Weight B D y)
    (wc : Weight (A+B) D t) : Add V.toSets x y t := by
  rcases (N.nonneg A).eq_or_lt with e|ha
  · subst A
    rw [zero_add] at wc
    exact .inl ⟨weight_zero hd wa,weight_unique wb wc⟩
  rcases (N.nonneg B).eq_or_lt with e|hb
  · subst B
    rw [add_zero] at wc
    exact .inr (.inl ⟨weight_zero hd wb,weight_unique wa wc⟩)
  refine .inr (.inr ⟨weight_pos ha hd wa,weight_pos hb hd wb,weight_pos (add_pos ha hb) hd wc,?_⟩)
  intro r
  apply (wc r).trans
  refine and_congr_right fun pr => ?_
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos pr
  constructor
  · intro l
    obtain ⟨p,q,s,lp,lq,g,h⟩ := split_frac ha hb hd ap bp ((frac_lt (A := a) (C := A+B) bp hd).mp l)
    exact ⟨_,_,_,.inl ((wa p).mpr lp),.inl ((wb q).mpr lq),g,h⟩
  · rintro ⟨p,q,s,m,n,g,h⟩
    obtain ⟨i,j,jp,rfl,il⟩ := below_or_zero ha hd wa m
    obtain ⟨k,l,lp,rfl,kl⟩ := below_or_zero hb hd wb n
    obtain rfl := (frac_sum jp lp).mp g
    apply (frac_lt (A := a) (C := A+B) bp hd).mpr
    apply cross_trans (times_pos jp lp) ((frac_lt bp (times_pos jp lp)).mp h)
    calc
      _ = i*D*l + k*D*j := by ring
      _ < A*j*l + B*l*j := add_lt_add (times_lt il lp) (times_lt kl jp)
      _ = _ := by ring

end
end IU11121.ProductSpace

