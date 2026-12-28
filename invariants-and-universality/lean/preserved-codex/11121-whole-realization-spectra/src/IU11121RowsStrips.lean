import IU11121RowsChainClass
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


def Splice (V : ZFCModel.{0}) (u a e t : V.obj) :=
  ∀ x y, V.atPair t x y ↔ (V.mem x u ∧ V.atPair a x y) ∨ (¬ V.mem x u ∧ V.atPair e x y)

def Strips (V : ZFCModel.{0}) (i b d s : V.obj) :=
  V.sub s d ∧ (∀ u v, V.mem u b → ProdSet V.toSets i u v → V.mem v s) ∧
    ∀ u a e t, V.mem u b → V.mem a s → V.mem e s → V.mem t d → Splice V u a e t → V.mem t s

theorem least_strips (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d) :
    ∃ s, Strips V i b d s ∧ ∀ t, Strips V i b d t → V.sub s t := by
  obtain ⟨s,hs⟩ := V.cut d (push i (push b (V.env d)))
    (fun z => ∀ t, Strips V (z 1) (z 2) (z 3) t → V.mem (z 0) t)
    (by unfold Strips ProdSet Splice;sets16410)
  have read (a) : V.mem a s ↔ V.mem a d ∧ ∀ t, Strips V i b d t → V.mem a t := hs a
  have least (t) (ht : Strips V i b d t) : V.sub s t := fun _ m => ((read _).mp m).2 t ht
  refine ⟨s,⟨fun _ m => ((read _).mp m).1,?_,?_⟩,least⟩
  · exact fun _ _ m h => (read _).mpr ⟨prod.2.2.1 _ ⟨_,_,sig.2.1,m,h⟩,fun _ ht => ht.2.1 _ _ m h⟩
  exact fun _ _ _ _ mu ma me mt sp => (read _).mpr ⟨mt,fun _ ht =>
    ht.2.2 _ _ _ _ mu (least _ ht _ ma) (least _ ht _ me) mt sp⟩

theorem strips_base (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d)
    (st : Strips V i b d s) (mu : V.mem u b) (mv : V.mem v b)
    (box : ProdSet V.toSets u v a) : V.mem a s := by
  obtain ⟨t,ct⟩ := V.cartesian i v
  obtain ⟨e,ce⟩ := V.cartesian i V.empty
  refine st.2.2 _ _ _ _ mu (st.2.1 _ _ mv ct) (st.2.1 _ _ (sigma_empty sig) ce)
    (prod.2.2.1 _ ⟨_,_,mu,mv,box⟩) ?_
  intro x y
  unfold Sets.atPair
  rw [prod_mem box,prod_mem ct,prod_mem ce]
  have := event_subset sig mu x
  have emp := V.laws.empty_spec y
  tauto

theorem strips_dual (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d)
    (st : Strips V i b d s) (least : ∀ t, Strips V i b d t → V.sub s t) : DualClosed V p s := by
  obtain ⟨T,hT⟩ := V.cut d (push p (V.env s)) (fun z =>
    ∃ a, V.mem a (z 2) ∧ Diff V.toSets (z 1) (z 0) a) (by unfold Diff;sets16410)
  change ∀ t, V.mem t T ↔ V.mem t d ∧ ∃ a, V.mem a s ∧ Diff V.toSets p t a at hT
  have ds := prod.2.1
  have steps : Strips V i b d T := by
    refine ⟨fun _ m => ((hT _).mp m).1,?_,?_⟩
    · intro u v mu cv
      obtain ⟨w,dw⟩ := difference V.laws i u
      obtain ⟨t,ct⟩ := V.cartesian i w
      have mv := prod.2.2.1 _ ⟨_,_,sig.2.1,mu,cv⟩
      refine (hT _).mpr ⟨mv,t,st.2.1 _ _ (sig.2.2.1 _ _ _ sig.2.1 mu dw) ct,?_⟩
      intro z
      constructor
      · intro m
        obtain ⟨x,y,mx,my,rfl⟩ := (ct _).mp m
        obtain ⟨h,no⟩ := (dw _).mp my
        exact ⟨(prod_mem prod.1).mpr ⟨mx,h⟩,fun k => no ((prod_mem cv).mp k).2⟩
      rintro ⟨m,no⟩
      obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp m
      exact (prod_mem ct).mpr ⟨mx,(dw _).mpr ⟨my,fun hit => no ((prod_mem cv).mpr ⟨mx,hit⟩)⟩⟩
    intro u a e t mu ma me mt sp
    obtain ⟨_,x,mx,dx⟩ := (hT _).mp ma
    obtain ⟨_,y,my,dy⟩ := (hT _).mp me
    obtain ⟨w,dw⟩ := difference V.laws p t
    refine (hT _).mpr ⟨mt,w,st.2.2 _ _ _ _ mu mx my (ds.2.2.1 _ _ _ ds.2.1 mt dw) ?_,dw⟩
    intro n m
    have eq := sp n m
    unfold Sets.atPair at *
    rw [dx,dy,dw,eq]
    tauto
  intro a e ma dif
  obtain ⟨_,t,mt,dt⟩ := (hT _).mp (least _ steps _ ma)
  exact (V.laws.ext _ _ fun z => (dt z).trans (dif z).symm) ▸ mt

end
end IU11121.Spectra.FreshRows
