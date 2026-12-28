import IU11121RowsDynkinSigma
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


theorem agreement_family (p : Probability V.toSets i b μ) (q : Probability V.toSets i b ν) :
    ∃ d, Dynkin V i b d ∧ ∀ a, V.mem a d ↔ V.mem a b ∧ V.app μ a = V.app ν a := by
  obtain ⟨_,mμ⟩ := p.2.1
  obtain ⟨_,mν⟩ := q.2.1
  obtain ⟨d,hd⟩ := V.cut b (push μ (V.env ν))
    (fun s => ∃ u, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) u) (by sets16410)
  have read (a) : V.mem a d ↔ V.mem a b ∧ V.app μ a = V.app ν a := by
    refine (hd _).trans (and_congr_right fun ma => ?_)
    exact ⟨fun ⟨_,h,k⟩ => (map_at mμ h).trans (map_at mν k).symm,fun e =>
      ⟨_,(mμ.2 _ ma).2,e.symm ▸ (mν.2 _ ma).2⟩⟩
  refine ⟨d,⟨fun _ m => ((read _).mp m).1,(read _).mpr ⟨p.1.2.1,
    same_unit p.2.2.2.2.1 q.2.2.2.2.1⟩,?_,?_⟩,read⟩
  · intro a e t ma me ea dif
    obtain ⟨ab,eq⟩ := (read _).mp ma
    obtain ⟨eb,h⟩ := (read _).mp me
    obtain ⟨mt,l⟩ := difference_law p ab eb ea dif
    rw [eq,h] at l
    exact (read _).mpr ⟨mt,IU11122.cut_add_cancel_left (q.2.2.1 _ eb) (p.2.2.1 _ mt)
      (q.2.2.1 _ mt) (q.2.2.1 _ ab) l (difference_law q ab eb ea dif).2⟩
  intro f a mf inc un
  have mb : V.Map f V.omega b :=
    ⟨mf.1,fun n mn => ⟨((read _).mp (mf.2 _ mn).1).1,(mf.2 _ mn).2⟩⟩
  refine (read _).mpr ⟨p.1.2.2.2 _ _ mb un,V.laws.ext _ _ fun z => ?_⟩
  rw [p.2.2.2.2.2.2 _ _ mb inc un,q.2.2.2.2.2.2 _ _ mb inc un]
  exact exists_congr fun n => and_congr_right fun mn => by rw [((read _).mp (mf.2 _ mn).1).2]

theorem ray_law_unique (bi : BorelI V.toSets i b)
    (p : Probability V.toSets i b μ) (q : Probability V.toSets i b ν)
    (same : ∀ t e, V.mem t i → Ray V.toSets i t e → V.app μ e = V.app ν e) :
    ∀ e, V.mem e b → V.app μ e = V.app ν e := by
  obtain ⟨s,hs⟩ := V.cut b (V.env i) (fun z => ProductSpace.Rays V (z 1) (z 0)) (ProductSpace.dRays V 1 0)
  have ms (e) : V.mem e s ↔ ProductSpace.Rays V i e :=
    (hs _).trans ⟨And.right,fun h => ⟨bi.2.2.1 _ h,h⟩⟩
  have pair : PairClosed V s s s := by
    intro a d t ma md cap
    obtain ⟨x,mx,hx⟩ := (ms _).mp ma
    obtain ⟨y,my,hy⟩ := (ms _).mp md
    apply (ms _).mpr
    rcases cut_total (interval_cut bi.1 mx) (interval_cut bi.1 my) with sub|sub
    · refine ⟨x,mx,fun z => ?_⟩
      rw [cap,hx,hy]
      exact ⟨And.left,fun h => ⟨h,h.1,strict_left h.2 sub⟩⟩
    refine ⟨y,my,fun z => ?_⟩
    rw [cap,hx,hy]
    exact ⟨And.right,fun h => ⟨⟨h.1,strict_left h.2 sub⟩,h⟩⟩
  obtain ⟨d,dyn,hd⟩ := agreement_family p q
  have sd : V.sub s d := by
    intro a ma
    obtain ⟨t,mt,h⟩ := (ms _).mp ma
    exact (hd _).mpr ⟨((hs _).mp ma).1,same _ _ mt h⟩
  exact fun e me => ((hd _).mp (dynkin_generated bi.2 ms pair dyn sd _ me)).2

end
end IU11121.Spectra.FreshRows
