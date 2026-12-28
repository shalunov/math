import IU11121RowsRankStable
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


theorem quiet_step (p : Probability V.toSets S c μ) (mx : V.mem x c) (my : V.mem y c)
    (sub : V.sub x y) (eq : V.app μ x = V.app μ y) (dif : Diff V.toSets y x t) :
    V.app μ t = V.empty := by
  obtain ⟨mt,add⟩ := difference_law p my mx sub dif
  have e := p.2.2.1 _ (sigma_empty p.1)
  rw [p.2.2.2.1] at e
  exact IU11122.cut_add_cancel_left (p.2.2.1 _ mx) (p.2.2.1 _ mt) e (p.2.2.1 _ my) add
    (.inr (.inl ⟨rfl,eq⟩))

theorem rank_tail (p : Probability V.toSets S c μ) (codes : OrderCodes V S c z F J) :
    ∃ a t, V.mem a V.omegaOne ∧ V.mem t c ∧ V.app μ t = V.empty ∧
      ∀ b, V.mem b V.omegaOne → V.mem a (V.succ b) → V.mem (V.app z b) t := by
  obtain ⟨g,K,chain⟩ := rank_chain p.1 codes
  obtain ⟨a,ma,eq⟩ := rank_stable p chain
  have me := next_countable ma
  have ae := (V.mem_succ a a).mpr (.inr rfl)
  let L := V.app g a
  let H := V.app g (V.succ a)
  have ml : V.Map L V.omega c := chain.1.2 _ ma
  have mh : V.Map H V.omega c := chain.1.2 _ me
  obtain ⟨R,hR⟩ := V.relate V.omega c (push L (V.env H)) (fun s =>
    ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) y ∧ Diff V.toSets y x (s 1))
    (by unfold Diff;int16410)
  obtain ⟨f,mf,ev⟩ := select hR (by
    intro n mn
    obtain ⟨t,ht⟩ := difference V.laws (V.app H n) (V.app L n)
    exact ⟨_,p.1.2.2.1 _ _ _ (mh.2 _ mn).1 (ml.2 _ mn).1 ht,_,_,(ml.2 _ mn).2,(mh.2 _ mn).2,ht⟩)
  have dif (n) (mn : V.mem n V.omega) :
      Diff V.toSets (V.app H n) (V.app L n) (V.app f n) := by
    obtain ⟨x,y,hx,hy,d⟩ := ev n mn
    change V.atPair L n x at hx
    change V.atPair H n y at hy
    rw [map_at ml hx,map_at mh hy]
    exact d
  obtain ⟨t,mt,un⟩ := union_event p.1 mf
  refine ⟨_,_,ma,mt,(null_sequence p mf (fun n mn => quiet_step p (ml.2 _ mn).1 (mh.2 _ mn).1
    (chain.2.2 _ _ _ me ae mn) (eq _ mn) (dif _ mn)) un).2,?_⟩
  intro b mb ab
  obtain ⟨n,mn,hit⟩ := (codes.1.2 _ mb).2 _ ab
  have rd (w) (mw : V.mem w V.omegaOne) : V.mem (V.app z b) (V.app (V.app g w) n) ↔ V.mem a w := by
    rw [(rank_band_iff codes mn).mp (chain.2.1 _ _ mw mn) b mb,hit]
  exact (un _).mpr ⟨_,mn,(dif _ mn _).mpr ⟨(rd _ me).mpr ae,fun h =>
    not_self V _ ((rd _ ma).mp h)⟩⟩

theorem rank_start (hs : ∀ y, V.mem y S ↔ IU11122.SignedCut V y)
    (rc : IU11122.Rays V S c) (p : Probability V.toSets S c μ) (na : Atomless V.toSets S μ)
    (mz : V.Map z V.omegaOne S) (ma : V.mem a V.omegaOne) :
    ∃ t, V.mem t c ∧ V.app μ t = V.empty ∧ ∀ b, V.mem b a → V.mem (V.app z b) t := by
  have me := next_countable ma
  obtain ⟨f,mf,of'⟩ := onto_of_small (below_one me) ⟨a,(V.mem_succ _ _).mpr (.inr rfl)⟩
  have sub := (one_ord V).1 _ me
  obtain ⟨R,hR⟩ := V.relate V.omega c (push f (V.env z)) (fun s =>
    ∃ w y, V.atPair (s 2) (s 0) w ∧ V.atPair (s 3) w y ∧ ∀ j, V.mem j (s 1) ↔ j = y)
    (by int16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro n mn
    have m := mz.2 _ (sub _ (mf.2 _ mn).1)
    exact ⟨_,IU11122.signed_singleton hs rc m.1,_,_,(mf.2 _ mn).2,m.2,singleton_iff V.laws _⟩)
  have eq (n) (mn : V.mem n V.omega) : V.app g n = V.singleton (V.app z (V.app f n)) := by
    obtain ⟨w,y,h,k,read⟩ := ev n mn
    change V.atPair f n w at h
    rw [map_at mf h,map_at mz k]
    exact V.laws.ext _ _ fun j => (read j).trans (singleton_iff V.laws _ _).symm
  obtain ⟨t,mt,un⟩ := union_event p.1 mg
  refine ⟨_,mt,(null_sequence p mg (fun n mn => by
    rw [eq _ mn,na _ (mz.2 _ (sub _ (mf.2 _ mn).1)).1]) un).2,?_⟩
  intro b mb
  obtain ⟨n,mn,rfl⟩ := of' _ ((V.mem_succ _ _).mpr (.inl mb))
  exact (un _).mpr ⟨_,mn,by rw [eq _ mn,singleton_iff V.laws]⟩

end
end IU11121.Spectra.FreshRows
