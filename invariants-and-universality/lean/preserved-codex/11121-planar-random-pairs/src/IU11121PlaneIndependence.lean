import IU11121TensorExact
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {μ ρ H : V.obj}

def RectangleLaw (V : ZFCModel.{0}) (d μ ρ : V.obj) :=
  ∀ a s v, V.mem a d → V.mem s d → ProdSet V.toSets a s v →
    CutProduct V (V.app μ a) (V.app μ s) (V.app ρ v)

theorem rectangle_law (P : Data V j x b c f g)
    (ps : PlaneSample V j x b g i d μ t u z ρ) : RectangleLaw V d μ ρ := by
  obtain ⟨y,_,_,_,g',l,Q,_,_,_,dist,_,_,prod,dr,_,_,p,q,⟨h,Lx,ex⟩,⟨w,Ly,ey⟩,sq⟩ := ps
  have apart : ApartAxes V V.omega h w := by
    intro a n ha hn eq
    rw [ex _ ha,ey _ hn] at eq
    exact Forcing.one_ne V.laws (ordered_inj (M := V) eq).1.symm
  intro a s v ha hs pr
  obtain ⟨a',ha',pa,ea⟩ := dist.2 _ ha
  obtain ⟨s',hs',ps',es⟩ := dist.2 _ hs
  obtain ⟨e,he,pe,ee⟩ := dr.2 _ (prod.2.2.1 _ ⟨_,_,ha,hs,pr⟩)
  rw [ea,es,ee]
  apply axes_independent P Q Lx Ly apart ha' hs' he
  intro r
  rw [pe,pa,ps']
  exact and_congr_right fun hr => by
    rw [sq.2 _ hr,prod_mem pr,and_iff_right (Lx.mp.2 _ hr).1,and_iff_right (Ly.mp.2 _ hr).1]

variable {W : ZFCModel.{0}} (R : RandomOver V W k) {F' : W.obj} {c' f' : V.obj}
def PointTest {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (j x b z ρ h a r : V.obj) :=
  V.mem r R.events ∧ V.app R.ν r = V.app ρ a ∧ Factor V R.bits R.space R.events r ∧
    ∃ e p, V.mem e b ∧ Pre V.toSets x z a e ∧ Lens V R.bits R.space j x h p ∧
      Pre V.toSets R.space p e r ∧ (ReadsEvent R j h e ↔ W.mem (R.old r) R.G)

def DistinctLaw {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (j x b z H u ρ : V.obj) :=
  ∀ α β a s, V.mem α k → V.mem β k → α ≠ β → V.mem a u → V.mem s u →
    ∃ r w e, PointTest R j x b z ρ (V.app H α) a r ∧
      PointTest R j x b z ρ (V.app H β) s w ∧ Intersection V.toSets r w e ∧
      V.mem e R.events ∧ Factor V R.bits R.space R.events e ∧
      CutProduct V (V.app ρ a) (V.app ρ s) (V.app R.ν e)

theorem distinct_law (G : Data V R.bits R.space R.events c' f' R.ν)
    (P : Data V j x b c f g)
    (pt : PairTests R F' j x b g l H) (ps : PlaneSample V j x b g i d μ t u z ρ) :
    DistinctLaw R j x b z H u ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,dr,_⟩ := ps
  intro α β a s hα hβ ne ha hs
  obtain ⟨a',ha',pa,ea⟩ := dr.2 _ ha
  obtain ⟨s',hs',ps',es⟩ := dr.2 _ hs
  obtain ⟨_,_,_,_,_,p,Lx,_⟩ := pt.2.2.1 _ hα
  obtain ⟨_,_,_,_,_,q,Ly,_⟩ := pt.2.2.1 _ hβ
  obtain ⟨r,hr,pr,er,fr⟩ := Lx.law_readout G P ha'
  obtain ⟨w,hw,pw,ew,fw⟩ := Ly.law_readout G P hs'
  obtain ⟨e,me⟩ := intersection V.laws r w
  have he := G.cap hr hw me
  have ap : ApartAxes V j (V.app H α) (V.app H β) :=
    fun m n hm hn h => ne (pt.1.2.2 _ _ _ _ hα hβ hm hn h)
  refine ⟨r,w,e,⟨hr,er.trans ea.symm,fr,a',p,ha',pa,Lx,pr,read_iff_filter P R G ha' Lx pr⟩,
    ⟨hw,ew.trans es.symm,fw,s',q,hs',ps',Ly,pw,read_iff_filter P R G hs' Ly pw⟩,
    me,he,factor_event G.alg he,?_⟩
  rw [ea,es]
  exact axes_independent G P Lx Ly ap ha' hs' he (by intro o; rw [me,pr,pw]; tauto)

end
end IU11121.ProductSpace
