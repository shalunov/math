import IU11121RowsMonotone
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


theorem chain_cap (sig : Sigma V.toSets i b) (chain : MonotoneFamily V b d) (a : V.obj) :
    ∃ T, MonotoneFamily V b T ∧ ∀ e, V.mem e T ↔ V.mem e b ∧
      ∃ t, V.mem t d ∧ Intersection V.toSets a e t := by
  obtain ⟨T,hT⟩ := V.cut b (push d (V.env a)) (fun z =>
    ∃ t, V.mem t (z 1) ∧ Intersection V.toSets (z 2) (z 0) t)
    (by unfold Intersection;sets16410)
  have tb : V.sub T b := fun _ m => ((hT _).mp m).1
  refine ⟨T,⟨tb,?_⟩,hT⟩
  intro f mf
  obtain ⟨R,hR⟩ := V.relate V.omega d (push f (V.env a)) (fun z =>
    ∃ e, V.atPair (z 2) (z 0) e ∧ Intersection V.toSets (z 3) e (z 1))
    (by unfold Intersection;sets16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro n mn
    obtain ⟨_,u,h,c⟩ := (hT _).mp (mf.2 _ mn).1
    exact ⟨u,h,_,(mf.2 _ mn).2,c⟩)
  have cap (n) (mn : V.mem n V.omega) : Intersection V.toSets a (V.app f n) (V.app g n) := by
    obtain ⟨e,h,c⟩ := ev n mn
    change V.atPair f n e at h
    rw [map_at mf h]
    exact c
  have mono (n k) (mn : V.mem n V.omega) (mk : V.mem k V.omega)
      (sub : V.sub (V.app f n) (V.app f k)) : V.sub (V.app g n) (V.app g k) := by
    intro z mz
    obtain ⟨ha,hf⟩ := (cap _ mn z).mp mz
    exact (cap _ mk z).mpr ⟨ha,sub _ hf⟩
  constructor
  · intro t inc un
    obtain ⟨u,hu⟩ := intersection V.laws a t
    have ig : Inc V.toSets g := fun n m => mono _ _ m (V.laws.infinity.1.2 _ m) (inc n m)
    refine (hT _).mpr ⟨sig.2.2.2 _ _ (codomain mf tb) un,u,(chain.2 _ mg).1 _ ig ?_,hu⟩
    intro z
    rw [hu,un]
    exact ⟨fun ⟨ha,n,m,h⟩ => ⟨_,m,(cap _ m z).mpr ⟨ha,h⟩⟩,fun ⟨n,m,h⟩ =>
      ⟨((cap _ m z).mp h).1,n,m,((cap _ m z).mp h).2⟩⟩
  intro t dec inf
  obtain ⟨u,hu⟩ := intersection V.laws a t
  have dg : Descending V g := fun n m => mono _ _ (V.laws.infinity.1.2 _ m) m (dec n m)
  refine (hT _).mpr ⟨infimum_event sig (codomain mf tb) inf,u,(chain.2 _ mg).2 _ dg ?_,hu⟩
  intro z
  rw [hu,inf]
  have zero := V.laws.infinity.1.1
  exact ⟨fun ⟨ma,h⟩ _ m => (cap _ m z).mpr ⟨ma,h _ m⟩,
    fun h => ⟨((cap _ zero _).mp (h _ zero)).1,fun _ m => ((cap _ m _).mp (h _ m)).2⟩⟩

def DualClosed (V : ZFCModel.{0}) (i d : V.obj) :=
  ∀ a e, V.mem a d → Diff V.toSets i a e → V.mem e d

theorem chain_dual (sig : Sigma V.toSets i b) (chain : MonotoneFamily V b d)
    (ds : DualClosed V i s) (sd : V.sub s d)
    (least : ∀ t, MonotoneFamily V b t → V.sub s t → V.sub d t) : DualClosed V i d := by
  obtain ⟨T,hT⟩ := V.cut b (push d (V.env i)) (fun z =>
    ∃ t, V.mem t (z 1) ∧ Diff V.toSets (z 2) (z 0) t)
    (by unfold Diff;sets16410)
  change ∀ a, V.mem a T ↔ V.mem a b ∧ ∃ t, V.mem t d ∧ Diff V.toSets i a t at hT
  have read (a t) (m : V.mem a T) (dif : Diff V.toSets i a t) : V.mem t d := by
    obtain ⟨_,u,mu,du⟩ := (hT _).mp m
    exact (V.laws.ext u t fun z => (du z).trans (dif z).symm) ▸ mu
  have tb : V.sub T b := fun _ m => ((hT _).mp m).1
  have mc : MonotoneFamily V b T := by
    refine ⟨tb,?_⟩
    intro f mf
    have mb := codomain mf tb
    obtain ⟨g,mg,dg,ig,sg,rg,ug⟩ := dual_sequence sig mb
    have gd : V.Map g V.omega d :=
      ⟨mg.1,fun _ m => ⟨read _ _ (mf.2 _ m).1 (dg _ m),(mg.2 _ m).2⟩⟩
    constructor
    · intro a inc un
      obtain ⟨t,dif⟩ := difference V.laws i a
      exact (hT _).mpr ⟨sig.2.2.2 _ _ mb un,t,(chain.2 _ gd).2 _ (ig inc) (rg _ _ dif un),dif⟩
    intro a dec inf
    obtain ⟨t,dif⟩ := difference V.laws i a
    exact (hT _).mpr ⟨infimum_event sig mb inf,t,(chain.2 _ gd).1 _ (sg dec) (ug _ _ dif inf),dif⟩
  have st : V.sub s T := by
    intro a ma
    obtain ⟨t,dif⟩ := difference V.laws i a
    exact (hT _).mpr ⟨chain.1 _ (sd _ ma),t,sd _ (ds _ _ ma dif),dif⟩
  exact fun a e ma => read a e (least _ mc st _ ma)

end
end IU11121.Spectra.FreshRows
