import IU11121RowsStrips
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


theorem strips_inter (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d)
    (st : Strips V i b d s) (least : ∀ t, Strips V i b d t → V.sub s t) :
    PairClosed V s s s := by
  have grow (a) (ma : V.mem a d)
      (base : ∀ x t v, V.mem x b → ProdSet V.toSets i x t →
        Intersection V.toSets a t v → V.mem v s) :
      ∀ e u, V.mem e s → Intersection V.toSets a e u → V.mem u s := by
    obtain ⟨T,hT⟩ := V.cut d (push a (V.env s))
      (fun z => ∃ t, V.mem t (z 2) ∧ Intersection V.toSets (z 1) (z 0) t)
      (by unfold Intersection;sets16410)
    change ∀ u, V.mem u T ↔ V.mem u d ∧ ∃ t, V.mem t s ∧ Intersection V.toSets a u t at hT
    have steps : Strips V i b d T := by
      refine ⟨fun _ m => ((hT _).mp m).1,?_,?_⟩
      · intro u v m h
        obtain ⟨e,cap⟩ := intersection V.laws a v
        exact (hT _).mpr ⟨st.1 _ (st.2.1 _ _ m h),e,base _ _ _ m h cap,cap⟩
      intro u x y t mu mx my mt sp
      obtain ⟨_,X,hx,cx⟩ := (hT _).mp mx
      obtain ⟨_,Y,hy,cy⟩ := (hT _).mp my
      obtain ⟨e,cap⟩ := intersection V.laws a t
      refine (hT _).mpr ⟨mt,e,st.2.2 _ _ _ _ mu hx hy (cap_event V.laws prod.2.1 ma mt cap) ?_,cap⟩
      intro n m
      have eq := sp n m
      unfold Sets.atPair at *
      rw [cx,cy,cap,eq]
      tauto
    intro e u me cap
    obtain ⟨_,t,mt,ct⟩ := (hT _).mp (least _ steps _ me)
    exact (V.laws.ext _ _ fun z => (ct z).trans (cap z).symm) ▸ mt
  intro a e u ma me cap
  apply grow _ (st.1 _ ma) _ _ _ me cap
  intro x t v mx h hv
  refine grow _ (st.1 _ (st.2.1 _ _ mx h)) ?_ _ _ ma (fun z => (hv z).trans and_comm)
  intro y t' v' my h' cap'
  obtain ⟨w,mw,cw⟩ := cap_meas sig mx my
  exact st.2.1 _ _ mw (rectangle_inter h h' (fun _ => ⟨fun m => ⟨m,m⟩,And.left⟩) cw cap')

theorem strip_induction (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d)
    (mc : MonotoneFamily V d t) (st : Strips V i b d t) : V.sub d t := by
  obtain ⟨s,hs,least⟩ := least_strips sig prod
  apply chain_class prod.2 mc (least _ st) (hs.2.1 _ _ sig.2.1 prod.1)
    (strips_inter sig prod hs least) (strips_dual sig prod hs least)
  rintro a ⟨u,v,mu,mv,box⟩
  exact strips_base sig prod hs mu mv box

end
end IU11121.Spectra.FreshRows
