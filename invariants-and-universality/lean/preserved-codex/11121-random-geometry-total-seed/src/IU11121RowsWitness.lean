import IU11121RowsQueries
import IU11122RegularUnionEnvelope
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


theorem switched (sig : Sigma V.toSets S c) (ma : V.mem a c) (P : Prop) :
    ∃ u, V.mem u c ∧ ∀ z, V.mem z u ↔ P ∧ V.mem z a := by
  by_cases h : P
  · exact ⟨a,ma,fun _ => (and_iff_right h).symm⟩
  exact ⟨V.empty,sigma_empty sig,fun _ => iff_of_false (V.laws.empty_spec _) (fun m => h m.1)⟩

theorem witness_event (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (ev : Evaluation V i b μ p d ρ A B C r) (sub : V.sub C Q)
    (n : V.obj) (hj : V.mem j V.omega) :
    ∃ e, V.mem e d ∧ ∀ x y v, V.mem x i → V.mem y i → Truth V A B C x y v →
      (V.atPair e x y ↔ Witness V f A B C n j x y v) := by
  have sig := ev.law.2.1.2.1
  have bi := ev.law.1.1
  obtain ⟨s,ms,read⟩ := query_event bi sq mf onto (V.app f j)
  obtain ⟨t,dt⟩ := difference V.laws i s
  have mi := bi.2.1.2.1
  have mt := bi.2.1.2.2.1 _ _ _ mi ms dt
  obtain ⟨u,pu⟩ := V.cartesian t i
  obtain ⟨w,pw⟩ := V.cartesian i t
  have mu := ev.law.2.1.2.2.1 u ⟨_,_,mt,mi,pu⟩
  have mw := ev.law.2.1.2.2.1 w ⟨_,_,mi,mt,pw⟩
  obtain ⟨X,mX,rx⟩ := switched sig mu (V.atPair A n (V.app f j))
  obtain ⟨Y,mY,ry⟩ := switched sig mw (V.atPair B n (V.app f j))
  obtain ⟨a,ma,_,dec⟩ := ev.sol.root sq sub hj
  obtain ⟨Z,mZ,rz⟩ := switched sig ma (V.atPair C n j)
  obtain ⟨D₀,mD,pD⟩ := IU11122.prefix_event_pair sig mX mY
  obtain ⟨E₀,mE,pE⟩ := IU11122.prefix_event_pair sig mD mZ
  refine ⟨_,mE,?_⟩
  intro x y v hx hy tv
  obtain ⟨v',tv',bit⟩ := dec _ _ hx hy
  obtain rfl := ev.rank.unique tv tv'
  have first : (∃ q, V.atPair f j q ∧ ((V.atPair A n q ∧ ¬ V.mem q x) ∨
      (V.atPair B n q ∧ ¬ V.mem q y))) ↔
      ((V.atPair A n (V.app f j) ∧ ¬ V.mem (V.app f j) x) ∨
       (V.atPair B n (V.app f j) ∧ ¬ V.mem (V.app f j) y)) :=
    ⟨fun ⟨q,e,h⟩ => (map_at mf e).symm ▸ h,fun h => ⟨_,(mf.2 _ hj).2,h⟩⟩
  unfold Witness
  rw [first,bit]
  unfold Sets.atPair
  rw [pE,pD,rx,ry,rz,prod_mem (V := V) pu,prod_mem (V := V) pw,dt,dt,read _ hx,read _ hy]
  simp only [hx,hy,true_and,and_true]
  exact Iff.rfl

def TrueAt (V : ZFCModel.{0}) (A B C x y v ω : V.obj) :=
  V.sub v ω ∧ ∀ n, V.mem n ω →
    (V.mem n v ↔ ¬ (Below V A n x ∨ Below V B n y ∨ Recursive.Seen V C n v))

def Detect (V : ZFCModel.{0}) (i f A B C n j e ω : V.obj) :=
  ∀ x y v, V.mem x i → V.mem y i → TrueAt V A B C x y v ω →
    (V.atPair e x y ↔ Witness V f A B C n j x y v)

theorem detectors (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (ev : Evaluation V i b μ p d ρ A B C r) (sub : V.sub C Q) (n : V.obj) :
    ∃ E, V.Map E V.omega d ∧ ∀ j, V.mem j V.omega →
      Detect V i f A B C n j (V.app E j) V.omega := by
  obtain ⟨T,hT⟩ := V.relate V.omega d
    (push i (push f (push A (push B (push C (push n (V.env V.omega)))))))
    (fun z => Detect V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1) (z 8))
    (by unfold Detect TrueAt Witness Below Recursive.Seen; sets16410)
  exact select hT (fun _ hj => witness_event sq mf onto ev sub n hj)

end
end IU11121.Spectra.FreshRows
