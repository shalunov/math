import IU11121RowsChainOps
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


theorem chain_pairs (sig : Sigma V.toSets i b) (dyn : MonotoneFamily V b d)
    (sd : V.sub s d) (least : ∀ t, MonotoneFamily V b t → V.sub s t → V.sub d t)
    (pair : PairClosed V s s d) : PairClosed V d d d := by
  have grow (a)
      (p : ∀ e u, V.mem e s → Intersection V.toSets a e u → V.mem u d) :
      ∀ e u, V.mem e d → Intersection V.toSets a e u → V.mem u d := by
    obtain ⟨T,hT,mem⟩ := chain_cap sig dyn a
    have st : V.sub s T := by
      intro e me
      obtain ⟨u,hu⟩ := intersection V.laws a e
      exact (mem _).mpr ⟨dyn.1 _ (sd _ me),u,p _ _ me hu,hu⟩
    intro e u me h
    obtain ⟨_,v,mv,hv⟩ := (mem _).mp (least _ hT st _ me)
    exact (V.laws.ext v u fun z => (hv _).trans (h z).symm) ▸ mv
  intro a e u ma me h
  apply grow a _ e u me h
  intro x y mx hy
  exact grow x (fun _ _ m k => pair _ _ _ mx m k) a y ma
    (fun z => (hy z).trans and_comm)

theorem chain_class {P : V.obj → Prop} (gen : Generated V.toSets i b P)
    (mc : MonotoneFamily V b d) (sd : V.sub s d) (full : V.mem i s)
    (pairs : PairClosed V s s s) (dual : DualClosed V i s) (base : ∀ a, P a → V.mem a s) :
    V.sub b d := by
  have sig := gen.1
  obtain ⟨T,cT,st,least⟩ := least_chain sig (fun _ m => mc.1 _ (sd _ m))
  have cap := chain_pairs sig cT st least (fun _ _ _ m n h => st _ (pairs _ _ _ m n h))
  have neg := chain_dual sig cT dual st least
  have dyn : Dynkin V i b T := by
    refine ⟨cT.1,st _ full,?_,fun f _ mf => (cT.2 f mf).1 _⟩
    intro a e t ma me _ dif
    obtain ⟨u,du⟩ := difference V.laws i e
    refine cap _ _ _ ma (neg _ _ me du) ?_
    intro z
    rw [du,dif]
    have := event_subset sig (cT.1 _ ma) z
    tauto
  have bt := gen.2.2 _ (dynkin_sigma sig dyn cap) (fun _ h => st _ (base _ h))
  exact fun _ m => least d mc sd _ (bt _ m)

end
end IU11121.Spectra.FreshRows
