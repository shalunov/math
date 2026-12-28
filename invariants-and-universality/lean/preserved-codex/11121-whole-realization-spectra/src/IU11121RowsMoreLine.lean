import IU11121RowsBounded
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


theorem map_extends (hf : V.Map f b (money V)) (hg : V.Map g e (money V)) (fg : V.sub f g)
    (ma : V.mem a b) : V.mem a e ∧ qty V f a = qty V g a := by
  have pa : V.atPair g a (V.app f a) := fg _ (hf.2 _ ma).2
  have m := (pair_domain hg pa).1
  refine ⟨m,amount_eq ?_⟩
  rw [qty_val hf ma,qty_val hg m,map_at hg pa]

theorem line_join (lc : Line V c) (mx : V.mem x (V.sUnion c)) (my : V.mem y (V.sUnion c)) :
    ∃ w, V.mem w c ∧ V.mem x w ∧ V.mem y w := by
  obtain ⟨u,mu,hx⟩ := (V.laws.union_spec _ _).mp mx
  obtain ⟨v,mv,hy⟩ := (V.laws.union_spec _ _).mp my
  rcases lc _ _ mu mv with l|l
  · exact ⟨_,mv,l _ hx,hy⟩
  exact ⟨_,mu,hx,l _ hy⟩

theorem line_map (lc : Line V c) (all : ∀ g, V.mem g c → More V i b d μ h g) :
    ∃ e, V.sub e d ∧ V.Map (V.sUnion c) e (money V) := by
  let w := V.sUnion c
  obtain ⟨e,ev⟩ := V.cut d (V.env w) (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  have rel : V.Rel e (money V) w (fun a u => V.atPair w a u) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z mz
    obtain ⟨g,mg,m⟩ := (V.laws.union_spec _ _).mp mz
    obtain ⟨_,_,_,ed,_,cg,_⟩ := all g mg
    obtain ⟨x,mx,rfl⟩ := cg.1.1 z m
    exact ⟨x,_,(ev x).mpr ⟨ed _ mx,_,mz⟩,(cg.1.2 _ mx).1,rfl⟩
  refine ⟨e,fun _ m => ((ev _).mp m).1,(rel.map ?_).1⟩
  intro a ma
  obtain ⟨_,y,p⟩ := (ev _).mp ma
  change V.atPair w a y at p
  obtain ⟨g,mg,m⟩ := (V.laws.union_spec _ _).mp p
  obtain ⟨_,_,_,_,_,cg,_⟩ := all _ mg
  have me := (pair_domain cg.1 (show V.atPair g a y from m)).2
  refine ⟨_,me,p,?_⟩
  intro z _ q
  obtain ⟨u,mu,l,r⟩ := line_join lc p q
  obtain ⟨_,_,_,_,_,cu,_⟩ := all u mu
  exact (map_at cu.1 (show V.atPair u a z from r)).symm.trans
    (map_at cu.1 (show V.atPair u a y from l))

theorem line_pair (lc : Line V c) (all : ∀ g, V.mem g c → More V i b d μ h g)
    (mp : V.Map (V.sUnion c) e (money V)) (ma : V.mem a e) (mt : V.mem t e) :
    ∃ j g, FieldE V i j ∧ V.sub g (V.sUnion c) ∧ ChargeE V j g ∧ BelowE V j g μ ∧
      V.mem a j ∧ V.mem t j := by
  obtain ⟨g,mg,l,r⟩ := line_join lc (mp.2 _ ma).2 (mp.2 _ mt).2
  obtain ⟨j,sj,_,_,_,cg,le⟩ := all _ mg
  exact ⟨_,_,sj,le_sup (sup_rule _ _) mg,cg,le,(pair_domain cg.1 l).1,(pair_domain cg.1 r).1⟩

end
end IU11121.Spectra.FreshRows
