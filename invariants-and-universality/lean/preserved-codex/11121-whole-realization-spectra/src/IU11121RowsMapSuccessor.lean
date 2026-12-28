import IU11121RowsLinked
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree

def FunctionBox (V : ZFCModel.{0}) (n a X : V.obj) :=
  ∀ f, V.mem f X ↔ V.Map f n a

theorem succ_function (mf : V.Map f n a) (my : V.mem y a) :
    ∃ g, V.Map g (V.succ n) a ∧ V.sub f g ∧ V.atPair g n y := by
  obtain ⟨r,hr⟩ := V.relate (V.succ n) a (push f (push n (V.env y)))
    (fun v => V.atPair (v 2) (v 0) (v 1) ∨ v 0 = v 3 ∧ v 1 = v 4) (by sets16410)
  have top := (V.mem_succ n n).mpr (.inr rfl)
  obtain ⟨g,mg,read⟩ := select hr (by
    intro i mi
    rcases (V.mem_succ _ _).mp mi with h|rfl
    · exact ⟨_,(mf.2 _ h).1,.inl (mf.2 _ h).2⟩
    exact ⟨y,my,.inr ⟨rfl,rfl⟩⟩)
  refine ⟨_,mg,?_,?_⟩
  · intro z m
    obtain ⟨i,mi,rfl⟩ := mf.1 z m
    have im := (V.mem_succ _ _).mpr (.inl mi)
    have k := (read _ im).resolve_right fun h => not_self V n ((show i = n from h.1) ▸ mi)
    change V.atPair f i (V.app g i) at k
    rw [map_at mf k]
    exact (mg.2 _ im).2
  have e := ((read _ top).resolve_left fun k => not_self V n (pair_domain mf k).1).2
  change V.app g n = y at e
  exact e ▸ (mg.2 _ top).2

def TailCode (V : ZFCModel.{0}) (n g t : V.obj) :=
  ∃ f y, t = V.ordered f y ∧ V.sub f g ∧ V.atPair g n y

theorem tail_exists (fn : FunctionBox V n a X) (prod : V.Product X a p)
    (mg : V.Map g (V.succ n) a) :
    ∃ t, V.mem t p ∧ TailCode V n g t := by
  have top := (V.mem_succ n n).mpr (.inr rfl)
  have sub : V.sub n (V.succ n) := fun i m => (V.mem_succ _ _).mpr (.inl m)
  obtain ⟨f,mf,read⟩ := restrict_map mg sub
  refine ⟨_,(product_entry prod _ _).mpr ⟨(fn _).mpr mf,(mg.2 _ top).1⟩,
    _,_,rfl,?_,(mg.2 _ top).2⟩
  intro z mz
  obtain ⟨i,mi,rfl⟩ := mf.1 z mz
  rw [read _ mi]
  exact (mg.2 _ (sub _ mi)).2

theorem tail_bijection (fn : FunctionBox V n a X) (fs : FunctionBox V (V.succ n) a Y)
    (prod : V.Product X a p) : V.Equinum Y p := by
  have sub (g t) (mg : V.mem g Y) (mt : V.mem t p) (h : TailCode V n g t) :
      ∃ f, V.Map f n a ∧ t = V.ordered f (V.app g n) ∧
        ∀ i, V.mem i n → V.app f i = V.app g i := by
    obtain ⟨f,y,rfl,k,l⟩ := h
    have mf := (fn _).mp ((product_entry prod _ _).mp mt).1
    have m := (fs _).mp mg
    refine ⟨_,mf,by rw [map_at m l],fun i mi => ?_⟩
    exact (map_at m (k _ (mf.2 _ mi).2)).symm
  obtain ⟨r,hr⟩ := V.relate Y p (V.env n)
    (fun s => TailCode V (s 2) (s 0) (s 1)) (by unfold TailCode;sets16410)
  obtain ⟨h,mh,read⟩ := select hr fun g m => tail_exists fn prod ((fs _).mp m)
  refine ⟨h,mh,?_,?_⟩
  · intro g u mg mu eq
    obtain ⟨f,_,hf,rg⟩ := sub _ _ mg (mh.2 _ mg).1 (read _ mg)
    obtain ⟨k,_,hk,ru⟩ := sub _ _ mu (mh.2 _ mu).1 (read _ mu)
    obtain ⟨rfl,e⟩ := ordered_inj (M:=V) (hf.symm.trans (eq.trans hk))
    apply V.map_ext ((fs _).mp mg) ((fs _).mp mu)
    intro i mi
    rcases (V.mem_succ _ _).mp mi with m|rfl
    · exact (rg _ m).symm.trans (ru _ m)
    exact e
  intro t mt
  obtain ⟨f,y,mf,my,rfl⟩ := (prod _).mp mt
  have m := (fn _).mp mf
  obtain ⟨g,mg,fg,gy⟩ := succ_function m my
  have s := (fs _).mpr mg
  obtain ⟨k,mk,hk,rg⟩ := sub _ _ s (mh.2 _ s).1 (read _ s)
  have e := V.map_ext mk m fun i mi => (rg _ mi).trans (map_at mg (fg _ (m.2 _ mi).2))
  exact ⟨_,s,by rw [hk,e,map_at mg gy]⟩

end
end IU11121.Spectra.FreshRows
