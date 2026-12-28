import IU11121RowsDynkin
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


def PairClosed (V : ZFCModel.{0}) (s t d : V.obj) :=
  ∀ a e u, V.mem a s → V.mem e t → Intersection V.toSets a e u → V.mem u d

theorem dynkin_cut (sig : Sigma V.toSets i b) (dyn : Dynkin V i b d)
    (ma : V.mem a d) :
    ∃ T, Dynkin V i b T ∧ ∀ e, V.mem e T ↔ V.mem e b ∧
      ∃ t, V.mem t d ∧ Intersection V.toSets a e t := by
  obtain ⟨T,hT⟩ := V.cut b (push d (V.env a)) (fun z =>
    ∃ t, V.mem t (z 1) ∧ Intersection V.toSets (z 2) (z 0) t)
    (by unfold Intersection;sets16410)
  have sub : V.sub a i := (V.laws.power_spec _ _).mp (sig.1 _ (dyn.1 _ ma))
  refine ⟨T,⟨fun _ m => ((hT _).mp m).1,(hT _).mpr ⟨sig.2.1,a,ma,fun z =>
    ⟨fun m => ⟨m,sub _ m⟩,And.left⟩⟩,?_,?_⟩,hT⟩
  · intro e f t me mf fe dif
    obtain ⟨eb,x,mx,hx⟩ := (hT _).mp me
    obtain ⟨fb,y,my,hy⟩ := (hT _).mp mf
    obtain ⟨u,hu⟩ := difference V.laws x y
    have yx : V.sub y x := fun z m =>
      (hx _).mpr ⟨((hy _).mp m).1,fe z ((hy _).mp m).2⟩
    refine (hT _).mpr ⟨sig.2.2.1 _ _ _ eb fb dif,u,dyn.2.2.1 _ _ _ mx my yx hu,?_⟩
    intro z
    change V.mem z u ↔ V.mem z a ∧ V.mem z t
    change Intersection V.toSets a e x at hx
    change Intersection V.toSets a f y at hy
    rw [hu,hx,hy,dif]
    tauto
  intro f t mf inc un
  have mb : V.Map f V.omega b :=
    ⟨mf.1,fun n mn => ⟨((hT _).mp (mf.2 _ mn).1).1,(mf.2 _ mn).2⟩⟩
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
  have ig : Inc V.toSets g := by
    intro n mn z mz
    obtain ⟨ha,hf⟩ := (cap _ mn z).mp mz
    exact (cap _ (V.laws.infinity.1.2 _ mn) z).mpr ⟨ha,inc n mn _ hf⟩
  obtain ⟨u,hu⟩ := intersection V.laws a t
  refine (hT _).mpr ⟨sig.2.2.2 _ _ mb un,u,dyn.2.2.2 _ _ mg ig ?_,hu⟩
  intro z
  rw [hu,un]
  exact ⟨fun ⟨ha,n,m,h⟩ => ⟨_,m,(cap _ m z).mpr ⟨ha,h⟩⟩,fun ⟨n,m,h⟩ =>
    ⟨((cap _ m z).mp h).1,n,m,((cap _ m z).mp h).2⟩⟩

theorem dynkin_pairs (sig : Sigma V.toSets i b) (dyn : Dynkin V i b d)
    (sd : V.sub s d) (least : ∀ t, Dynkin V i b t → V.sub s t → V.sub d t)
    (pair : PairClosed V s s d) : PairClosed V d d d := by
  have grow (a) (ma : V.mem a d)
      (p : ∀ e u, V.mem e s → Intersection V.toSets a e u → V.mem u d) :
      ∀ e u, V.mem e d → Intersection V.toSets a e u → V.mem u d := by
    obtain ⟨T,hT,mem⟩ := dynkin_cut sig dyn ma
    have st : V.sub s T := by
      intro e me
      obtain ⟨u,hu⟩ := intersection V.laws a e
      exact (mem _).mpr ⟨dyn.1 _ (sd _ me),u,p _ _ me hu,hu⟩
    intro e u me h
    obtain ⟨_,v,mv,hv⟩ := (mem _).mp (least _ hT st _ me)
    exact (V.laws.ext v u fun z => (hv _).trans (h z).symm) ▸ mv
  intro a e u ma me h
  apply grow a ma _ e u me h
  intro x y mx hy
  exact grow x (sd _ mx) (fun _ _ m k => pair _ _ _ mx m k) a y ma
    (fun z => (hy z).trans and_comm)

end
end IU11121.Spectra.FreshRows
