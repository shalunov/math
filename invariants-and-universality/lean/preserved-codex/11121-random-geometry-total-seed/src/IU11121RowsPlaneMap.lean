import IU11121RowsViewMap
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem union_pull (mA : V.Map A I b) (mB : V.Map B I c)
    (pre : ∀ n, V.mem n I → Pre V.toSets x f (V.app A n) (V.app B n))
    (su : V.sub u I) (ca : Cup V u A a) (cd : Cup V u B d) : Pre V.toSets x f a d := by
  intro z
  rw [(cup_iff mA su).mp ca,(cup_iff mB su).mp cd]
  constructor
  · rintro ⟨n,mn,m⟩
    obtain ⟨h,e⟩ := (pre _ (su _ mn) z).mp m
    exact ⟨h,n,mn,e⟩
  rintro ⟨h,n,mn,e⟩
  exact ⟨n,mn,(pre _ (su _ mn) z).mpr ⟨h,e⟩⟩

theorem sample_map (ps : PlaneSample V j x b g i B μ t D z ρ) :
    (∃ y, V.Map z x y) ∧ Distribution V x b g z t D ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,dist,_,_,_,_,_,_,ev⟩ := ps
  exact ⟨ev.1,dist⟩

theorem sample_mass (dist : Distribution V x b g z t D ρ)
    (ma : V.mem a D) (pre : Pre V.toSets x z a e) :
    V.mem e b ∧ V.app g e = V.app ρ a := by
  obtain ⟨u,mu,pr,eq⟩ := dist.2 _ ma
  obtain rfl := pre_eq (V := V) pre pr
  exact ⟨mu,eq.symm⟩

variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

theorem point_matrix {H : V.obj} (pt : PairTests R U' j x b g l H)
    (ps : PlaneSample V j x b g i B μ t D z ρ) (mA : V.Map A V.omega D) :
    ∃ Z U, V.Map Z k U ∧ ∀ m, V.mem m k →
      V.Map (V.app Z m) V.omega R.events ∧
      (∀ n, V.mem n V.omega → PointTest R j x b z ρ (V.app H m) (V.app A n) (V.app (V.app Z m) n)) ∧
      (∀ u d, V.sub u V.omega → Cup V u (V.app Z m) d →
        ∃ a, V.mem a D ∧ Cup V u A a ∧ V.app R.ν d = V.app ρ a) ∧
      ∀ w, Row V R.bits m w → ∀ n, V.mem n V.omega → Controls V R.space (V.app (V.app Z m) n) w := by
  obtain ⟨⟨_,mz⟩,dist⟩ := sample_map ps
  obtain ⟨L,mL,pl⟩ := gather mz mA (c := b) (fun n mn => by
    obtain ⟨e,me,pr,_⟩ := dist.2 _ (mA.2 _ mn).1
    exact ⟨e,me,pr⟩)
  obtain ⟨K,_,mK,lens⟩ := view_map G.alg.1 P.alg.1 pt.1
  obtain ⟨Z,U,mZ,pre⟩ := many_pull mK (fun m mm => (lens m mm).meas G P) mL
  refine ⟨Z,U,mZ,?_⟩
  intro m mm
  obtain ⟨mv,pv⟩ := pre m mm
  have ls := lens m mm
  refine ⟨mv,?_,?_,?_⟩
  · intro n mn
    have me := (mL.2 _ mn).1
    obtain ⟨mr,er⟩ := ls.law G P me (pv n mn)
    exact ⟨mr,er.trans (sample_mass dist (mA.2 _ mn).1 (pl n mn)).2,factor_event G.alg mr,
      _,_,me,pl n mn,ls,pv n mn,read_iff_filter P R G me ls (pv n mn)⟩
  · intro u d su cd
    obtain ⟨a,ma,ca⟩ := slice_cup dist.1.1 (sub_bound su) mA su
    obtain ⟨e,me,ce⟩ := slice_cup P.alg.2.1 (sub_bound su) mL su
    have ea := (sample_mass dist ma (union_pull mA mL pl su ca ce)).2
    have ed := (ls.law G P me (union_pull mL mv pv su ce cd)).2
    exact ⟨a,ma,ca,ed.trans ea⟩
  intro w row n mn
  exact column_controls (R := R) (pt.2.1 _ mm) ls (pv n mn) P.alg.1 row

end
end IU11121.Spectra.FreshRows
