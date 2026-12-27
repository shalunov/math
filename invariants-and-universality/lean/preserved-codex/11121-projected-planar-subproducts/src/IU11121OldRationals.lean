import IU11121AcceptMatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} (R : RandomOver V W k)

theorem old_num (n) : W.mem (R.old n) W.omega ↔ V.mem n V.omega := by
  rw [← lift_omega R,lift_mem]

theorem old_ne (n) : R.old n ≠ W.empty ↔ n ≠ V.empty := by
  rw [← lift_empty R]
  exact not_congr ⟨R.inj _ _,congrArg _⟩

theorem old_equinum (h : V.Equinum a b) : W.Equinum (R.old a) (R.old b) := by
  obtain ⟨f,m,i,o⟩ := h
  obtain ⟨mf,ev⟩ := lift_map R m
  refine ⟨_,mf,?_,?_⟩
  · intro u v hu hv e
    obtain ⟨x,hx,rfl⟩ := (R.membership _ _).mp hu
    obtain ⟨y,hy,rfl⟩ := (R.membership _ _).mp hv
    rw [ev _ hx,ev _ hy] at e
    exact congrArg _ (i _ _ hx hy (R.inj _ _ e))
  intro u hu
  obtain ⟨y,hy,rfl⟩ := (R.membership _ _).mp hu
  obtain ⟨x,hx,rfl⟩ := o y hy
  exact ⟨_,(lift_mem R _ _).mpr hx,ev _ hx⟩

theorem old_mul (h : NatMul V.toSets a b c) :
    NatMul W.toSets (R.old a) (R.old b) (R.old c) := by
  obtain ⟨hc,p,pr,eq⟩ := h
  exact ⟨(old_num R _).mpr hc,_,lift_set_product R pr,old_equinum R eq⟩

theorem old_factor {z : W.obj} (ha : V.mem a V.omega) (hb : V.mem b V.omega)
    (h : NatMul W.toSets (R.old a) (R.old b) z) :
    ∃ c, NatMul V.toSets a b c ∧ R.old c = z := by
  have e := (mul_iff (A := ⟨a,ha⟩) (B := ⟨b,hb⟩)).mpr rfl
  have eq (n : W.obj) := (mul_iff (n := n) (A := ⟨R.old a,(old_num R _).mpr ha⟩)
    (B := ⟨R.old b,(old_num R _).mpr hb⟩))
  exact ⟨_,e,((eq _).mp (old_mul R e)).trans ((eq _).mp h).symm⟩

theorem old_ratio (q a b) : Ratio W.toSets (R.old q) (R.old a) (R.old b) ↔
    Ratio V.toSets q a b := by
  unfold Ratio
  rw [old_num R,old_num R,old_ne R,← lift_ordered R]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨R.inj _ _,congrArg _⟩

theorem ratio_parts {q u v : W.obj} (h : Ratio W.toSets q u v) :
    ∃ a b, V.mem a V.omega ∧ V.mem b V.omega ∧ R.old a = u ∧ R.old b = v := by
  have e := lift_omega R
  obtain ⟨a,ha,ea⟩ := (R.membership _ _).mp (e.symm ▸ h.1)
  obtain ⟨b,hb,eb⟩ := (R.membership _ _).mp (e.symm ▸ h.2.1)
  exact ⟨a,b,ha,hb,ea,eb⟩

theorem old_positive (q) : PosRat W.toSets (R.old q) ↔ PosRat V.toSets q := by
  constructor
  · rintro ⟨u,v,h,n⟩
    obtain ⟨a,b,_,_,rfl,rfl⟩ := ratio_parts R h
    exact ⟨a,b,(old_ratio R _ _ _).mp h,(old_ne R _).mp n⟩
  rintro ⟨a,b,h,n⟩
  exact ⟨_,_,(old_ratio R _ _ _).mpr h,(old_ne R _).mpr n⟩

theorem positive_old {u : W.obj} (h : PosRat W.toSets u) :
    ∃ q, PosRat V.toSets q ∧ R.old q = u := by
  obtain ⟨x,y,r,_⟩ := id h
  obtain ⟨a,b,_,_,rfl,rfl⟩ := ratio_parts R r
  have eq := (lift_ordered R a b).trans r.2.2.2.symm
  exact ⟨_,(old_positive R _).mp (eq.symm ▸ h),eq⟩

theorem old_rat_lt (q r) : RatLT W.toSets (R.old q) (R.old r) ↔ RatLT V.toSets q r := by
  constructor
  · rintro ⟨a,b,c,d,x,y,h,l,u,v,m⟩
    obtain ⟨a',b',ha,hb,rfl,rfl⟩ := ratio_parts R h
    obtain ⟨c',d',hc,hd,rfl,rfl⟩ := ratio_parts R l
    obtain ⟨x',hx,rfl⟩ := old_factor R ha hd u
    obtain ⟨y',hy,rfl⟩ := old_factor R hc hb v
    exact ⟨_,_,_,_,_,_,(old_ratio R _ _ _).mp h,(old_ratio R _ _ _).mp l,hx,hy,
      (lift_mem R _ _).mp m⟩
  rintro ⟨a,b,c,d,x,y,h,l,u,v,m⟩
  exact ⟨_,_,_,_,_,_,(old_ratio R _ _ _).mpr h,(old_ratio R _ _ _).mpr l,
    old_mul R u,old_mul R v,(lift_mem R _ _).mpr m⟩

end
end IU11121.Spectra
