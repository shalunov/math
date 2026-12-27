import IU11121SplitLaw
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ : W'.obj}

open IU11121.Extension IU11121.Forcing

theorem restricted_controls (sp : Subproduct R R' p) (pre : Pre V.toSets R.space p a u) :
    Controls V R.space u R'.bits := by
  intro r t hr ht eq
  have mp := sp.2.2.2.1.1
  have read := sp.2.2.2.2.1
  have same : V.app p r = V.app p t := by
    apply V.map_ext ((R'.product.2.1 _).mp (mp.2 r hr).1)
      ((R'.product.2.1 _).mp (mp.2 t ht).1)
    intro i hi
    have hj := sp.2.2.1 i hi
    have mr := (R.product.2.1 _).mp hr
    have mt := (R.product.2.1 _).mp ht
    exact (read _ hr i hi).trans ((map_at mr
      ((eq i _ hi).mpr (mt.2 _ hj).2)).trans (read _ ht i hi).symm)
  rw [pre,pre,and_iff_right hr,and_iff_right ht,same]

theorem column_controls {h' : V.obj} (col : Col V h' j f z)
    (lens : Lens V R.bits R.space j x h' q) (pre : Pre V.toSets R.space q a u)
    (space : Space V j x) (row : ∀ w, V.mem w t ↔ V.mem w R.bits ∧ ∃ n, w = V.ordered z n) :
    Controls V R.space u t := by
  intro r d hr hd eq
  have same : V.app q r = V.app q d := by
    apply V.map_ext ((space _).mp (lens.mp.2 r hr).1) ((space _).mp (lens.mp.2 d hd).1)
    intro i hi
    have hj := (lens.mh.2 _ hi).1
    have mt := (row _).mpr ⟨hj,_,col _ hi⟩
    have mr := (R.product.2.1 _).mp hr
    have md := (R.product.2.1 _).mp hd
    exact (lens.view _ hr i hi).trans ((map_at mr
      ((eq _ _ mt).mpr (md.2 _ hj).2)).trans (lens.view _ hd i hi).symm)
  rw [pre,pre,and_iff_right hr,and_iff_right hd,same]

/-- The probability law of any ground planar observation against every
event of the restricted forcing, including the actual filter readouts. -/
def FreshLaw {V W W' : ZFCModel.{0}} {k l : V.obj} (R : RandomOver V W k)
    (S : RandomOver V W' l) (p j x b z H u ρ : V.obj) :=
  ∀ α, V.mem α k → ¬ V.mem α l → ∀ a, V.mem a u →
    ∃ w, PointTest R j x b z ρ (V.app H α) a w ∧
      ∀ d, V.mem d S.events → ∃ v e,
        V.mem v R.events ∧ Pre V.toSets R.space p d v ∧ V.app R.ν v = V.app S.ν d ∧
        (W.mem (R.old v) R.G ↔ W'.mem (S.old d) S.G) ∧ Intersection V.toSets v w e ∧
        V.mem e R.events ∧ CutProduct V (V.app S.ν d) (V.app ρ a) (V.app R.ν e)

theorem fresh_law {c' f' m H : V.obj} {F' : W.obj}
    (sp : Subproduct R R' p) (G : Data V R.bits R.space R.events c' f' R.ν)
    (P : Data V j x b c f g)
    (pt : PairTests R F' j x b g m H) (ps : PlaneSample V j x b g i d μ t u z ρ) :
    FreshLaw R R' p j x b z H u ρ := by
  intro α hα outside a ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,dr,_⟩ := ps
  obtain ⟨e,he,read,law⟩ := dr.2 _ ha
  obtain ⟨_,_,_,_,_,q,lens,_⟩ := pt.2.2.1 _ hα
  obtain ⟨w,hw,pre,eq,fac⟩ := lens.law_readout G P he
  have mass := eq.trans law.symm
  refine ⟨w,⟨hw,mass,fac,e,q,he,read,lens,pre,read_iff_filter P R G he lens pre⟩,?_⟩
  intro a' ma
  obtain ⟨v,mv,pv⟩ := sp.2.2.2.1.2 _ ma
  obtain ⟨ev,truth⟩ := sp.2.2.2.2.2 _ _ ma pv
  obtain ⟨r,cap⟩ := intersection V.laws v w
  obtain ⟨row,hrow⟩ := V.cut R.bits (V.env α)
    (fun e => ∃ n, e 0 = V.ordered (e 1) n) (by sets16410)
  have dis : Disjoint V.toSets R'.bits row := by
    intro o h m
    obtain ⟨_,n,e⟩ := (hrow _).mp m
    change o = V.ordered α n at e
    subst o
    exact outside ((prod_mem R'.product.1).mp h).1
  have col := column_controls (R := R) (t := row) (pt.2.1 _ hα) lens pre P.alg.1 hrow
  obtain ⟨mr,prod⟩ := support_law G mv hw sp.2.2.1 (fun _ h => ((hrow _).mp h).1)
    dis (restricted_controls sp pv) col cap
  rw [ev,mass] at prod
  exact ⟨v,r,mv,pv,ev,truth,cap,mr,prod⟩

end
end IU11121.Spectra
