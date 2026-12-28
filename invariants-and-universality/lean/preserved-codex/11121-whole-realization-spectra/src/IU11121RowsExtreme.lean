import IU11121RowsDeterministic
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


theorem lower_selector (sy : Sigma V.toSets y c) (prod : Product V.toSets i b y c p d)
    (mh : V.Map h i y) (law : Graph V.toSets i b y p d μ f ν)
    (miss : ∀ t, V.mem t d → ¬ Hit V.toSets i h t → V.app ν t = V.empty) :
    SelectorLaw V i b μ h d ν := by
  intro a u ma mu read
  obtain ⟨e,box,eq⟩ := law.2.1 _ mu
  have me := prod.2.2.1 _ ⟨_,_,mu,sy.2.1,box⟩
  have hit (x) (mx : V.mem x i) : V.atPair a x (V.app h x) ↔ V.atPair e x (V.app h x) := by
    exact ((and_iff_right mx).symm.trans (read _).symm).trans
      ((and_iff_left (mh.2 _ mx).1).symm.trans (prod_mem box).symm)
  exact (sub_eq (V := V) (mass_on_trace law.1 ma me hit miss)
    (mass_on_trace law.1 me ma (fun _ m => (hit _ m).symm) miss)).trans eq

theorem zero_pair (xy : Add V.toSets x y t) (zz : Add V.toSets V.empty V.empty t) :
    x = V.empty ∧ y = V.empty := by
  have et : V.empty = t := by
    rcases zz with h|h|h
    · exact h.2
    · exact h.2
    exact (h.1 rfl).elim
  rcases xy with h|h|h
  · exact ⟨h.1,h.2.trans et.symm⟩
  · exact ⟨h.2.trans et.symm,h.1⟩
  exact (h.2.2.1 et.symm).elim

theorem selector_extreme (pr : Probability V.toSets i b μ) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (mh : Meas V.toSets i b y c h)
    (law : Graph V.toSets i b y p d μ f ν) (car : SelectorLaw V i b μ h d ν) :
    Extreme V.toSets d (Graph V.toSets i b y p d μ f) ν := by
  refine ⟨law,?_⟩
  intro X Y gx gy mix
  have zero (t) (mt : V.mem t d) (miss : ¬ Hit V.toSets i h t) :
      V.app X t = V.empty ∧ V.app Y t = V.empty := by
    obtain ⟨_,xy,zz⟩ := mix _ mt
    rw [carries_null pr prod mh car mt miss] at zz
    exact zero_pair xy zz
  have lx := lower_selector sy prod mh.1 gx fun _ m n => (zero _ m n).1
  have ly := lower_selector sy prod mh.1 gy fun _ m n => (zero _ m n).2
  obtain ⟨_,mx⟩ := gx.1.2.1
  obtain ⟨_,my⟩ := gy.1.2.1
  apply IU11122.maps_same mx my
  intro a ma
  obtain ⟨u,mu,read⟩ := graph_test pr.1 prod mh ma
  exact (lx a u ma mu read).trans (ly a u ma mu read).symm

theorem extremes_from_agreement (lb : Leb V.toSets i b μ)
    (na : Atomless V.toSets i μ) (ag : IU11122.RealAgreement V) :
    ForGraphs V.toSets i b μ (HasExtreme V.toSets) := by
  intro y c p d f std prod mf
  obtain ⟨h,part⟩ := full_agreement lb.2.1 mf (local_standard lb na ag std)
  obtain ⟨ν,law,car⟩ := graph_push lb.2.1 std.2.1 prod part
  exact ⟨_,selector_extreme lb.2.1 std.2.1 prod part.1 law car⟩

end
end IU11121.Spectra.FreshRows
