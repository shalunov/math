import IU11121RowsFullAgreement
import IU11121GraphMorphism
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


def SelectorLaw (V : ZFCModel.{0}) (i b μ h d ν : V.obj) :=
  ∀ a u, V.mem a d → V.mem u b →
    (∀ x, V.mem x u ↔ V.mem x i ∧ V.atPair a x (V.app h x)) → V.app ν a = V.app μ u

theorem graph_observation (sig : Sigma V.toSets i b) (prod : Product V.toSets i b y c p d)
    (mh : Meas V.toSets i b y c h) (point : GraphPoint V i p h g) :
    Meas V.toSets i b p d g := by
  apply IU11122.measurable_generated prod.2 sig point.1
  rintro a ⟨u,v,mu,mv,box⟩
  obtain ⟨s,ms,ps⟩ := mh.2 _ mv
  obtain ⟨e,me,cap⟩ := cap_meas sig mu ms
  refine ⟨e,me,?_⟩
  intro x
  rw [cap,ps]
  by_cases mx : V.mem x i
  · rw [point.2 _ mx,prod_mem box]
    tauto
  tauto

theorem graph_test (sig : Sigma V.toSets i b) (prod : Product V.toSets i b y c p d)
    (mh : Meas V.toSets i b y c h) (ma : V.mem a d) :
    ∃ u, V.mem u b ∧ ∀ x, V.mem x u ↔ V.mem x i ∧ V.atPair a x (V.app h x) := by
  obtain ⟨g,pg⟩ := graph_point prod.1 mh.1
  obtain ⟨u,mu,pre⟩ := (graph_observation sig prod mh pg).2 _ ma
  exact ⟨_,mu,fun x => (pre x).trans (and_congr_right fun mx => by rw [pg.2 x mx];rfl)⟩

theorem graph_push (pr : Probability V.toSets i b μ) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (part : Part V i b μ y c f h i) :
    ∃ ν, Graph V.toSets i b y p d μ f ν ∧ SelectorLaw V i b μ h d ν := by
  obtain ⟨g,pg⟩ := graph_point prod.1 part.1.1
  have obs := graph_observation pr.1 prod part.1 pg
  obtain ⟨ν,pν,pushν⟩ := IU11122.push_probability pr prod.2.1 obs
  have val : SelectorLaw V i b μ h d ν := by
    intro a u ma mu read
    exact pushν a u ma mu fun x => (read _).trans (and_congr_right fun mx => by rw [pg.2 _ mx];rfl)
  refine ⟨ν,⟨pν,?_,?_⟩,val⟩
  · intro u mu
    obtain ⟨t,box⟩ := V.cartesian u y
    refine ⟨t,box,val _ _ (prod.2.2.1 _ ⟨_,_,mu,sy.2.1,box⟩) mu ?_⟩
    intro x
    exact ⟨fun m => by
      have mx := event_subset pr.1 mu _ m
      exact ⟨mx,(prod_mem box).mpr ⟨m,(part.1.1.2 _ mx).1⟩⟩,
      fun m => ((prod_mem box).mp m.2).1⟩
  intro a ma miss
  obtain ⟨u,mu,read⟩ := graph_test pr.1 prod part.1 ma
  rw [val _ _ ma mu read]
  apply part.2 u mu (event_subset pr.1 mu)
  intro x mx eq
  obtain ⟨xi,hit⟩ := (read _).mp mx
  rw [eq] at hit
  exact miss ⟨_,xi,hit⟩

theorem mass_on_trace (pν : Probability V.toSets p d ν)
    (ma : V.mem a d) (me : V.mem e d)
    (eq : ∀ x, V.mem x i → (V.atPair a x (V.app h x) ↔ V.atPair e x (V.app h x)))
    (miss : ∀ t, V.mem t d → ¬ Hit V.toSets i h t → V.app ν t = V.empty) :
    V.sub (V.app ν a) (V.app ν e) := by
  obtain ⟨t,dt⟩ := difference V.laws a e
  have mt := pν.1.2.2.1 _ _ _ ma me dt
  have zero := miss _ mt fun ⟨x,mx,hit⟩ =>
    ((dt _).mp hit).2 ((eq _ mx).mp ((dt _).mp hit).1)
  exact IU11122.measure_le_off_patch pν ma me mt zero fun _ _ no hit =>
    Classical.byContradiction fun bad => no ((dt _).mpr ⟨hit,bad⟩)

theorem carries_null (pr : Probability V.toSets i b μ)
    (prod : Product V.toSets i b y c p d) (mh : Meas V.toSets i b y c h)
    (car : SelectorLaw V i b μ h d ν) (ma : V.mem a d) (miss : ¬ Hit V.toSets i h a) :
    V.app ν a = V.empty := by
  obtain ⟨u,mu,read⟩ := graph_test pr.1 prod mh ma
  have eq : u = V.empty := empty_bound (V := V) (fun x m =>
    (miss ⟨x,(read _).mp m⟩).elim)
  rw [car _ _ ma mu read,eq,pr.2.2.2.1]

end
end IU11121.Spectra.FreshRows
