import IU11121RecursiveLabels
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem Labels.test {left : Bool} (lab : Labels V i f A left)
    (mf : V.Map f s V.omega) (inj : V.InjOn f s) (fa : V.atPair f a n)
    (hx : V.mem x i) (hy : V.mem y i)
    (below : Below V A n (if left then x else y)) : ¬ V.atPair a x y := by
  obtain ⟨q,e,h⟩ := below
  obtain ⟨_,_,fb,_,m,l⟩ := (lab _ _).mp e
  obtain rfl := same_node mf inj fa fb
  exact fun p => (l _ _ hx hy).mp p ⟨q,m,h⟩

theorem Labels.read {left : Bool} (lab : Labels V i f A left)
    (fa : V.atPair f a n) (ht : V.mem t i) (l : Leaf V i a t left)
    (hx : V.mem x i) (hy : V.mem y i) (no : ¬ Below V A n (if left then x else y)) :
    V.atPair a x y :=
  (l _ _ hx hy).mpr fun ⟨_,m,h⟩ => no ⟨_,(lab _ _).mpr ⟨_,_,fa,ht,m,l⟩,h⟩

theorem encode (pl : Plans V i p D r) (pr : ProdSet V.toSets i i p)
    (hull : Hull V D r V.omega a s) (mf : V.Map f s V.omega) (inj : V.InjOn f s)
    (la : Labels V i f A true) (lb : Labels V i f B false) (edges : Arrows V r f C) :
    Decodes V i A B C (V.app f a) a := by
  intro x y hx hy
  obtain ⟨v,hv⟩ := V.cut V.omega (push f (push x (V.env y)))
    (fun z => ∀ b, V.atPair (z 1) b (z 0) → V.atPair b (z 2) (z 3)) (by sets16410)
  have at_node {b n} (fn : V.atPair f b n) : V.mem n v ↔ V.atPair b x y :=
    (hv _).trans ⟨fun h => h.2 _ fn,fun h => ⟨(pair_domain mf fn).2,
      fun e fe => (same_node mf inj fn fe) ▸ h⟩⟩
  refine ⟨v,⟨fun _ m => ((hv _).mp m).1,?_⟩,at_node (mf.2 _ hull.2.2.1).2⟩
  intro n hn
  constructor
  · intro h
    rintro (z|z|⟨m,e,mv⟩)
    · obtain ⟨_,edge,_⟩ := id z
      obtain ⟨_,_,fn,_⟩ := (la _ _).mp edge
      exact la.test mf inj fn hx hy z ((at_node fn).mp h)
    · obtain ⟨_,edge,_⟩ := id z
      obtain ⟨_,_,fn,_⟩ := (lb _ _).mp edge
      exact lb.test mf inj fn hx hy z ((at_node fn).mp h)
    obtain ⟨u,k,w,fn,uk,wk,fm⟩ := (edges _ _).mp e
    rcases (pl.2.2.1 _ _ uk).2.2 with nor|leaf
    · exact ((nor _).mp ((at_node fn).mp h)).2 ⟨w,wk,(at_node fm).mp mv⟩
    exact leaf.1 _ wk
  intro no
  refine (hv _).mpr ⟨hn,?_⟩
  intro b fn
  change V.atPair f b n at fn
  change V.atPair b x y
  have bs := (pair_domain mf fn).1
  obtain ⟨_,k,bk⟩ := (pl.1 _).mp (hull.1 _ bs)
  rcases (pl.2.2.1 _ _ bk).2.2 with nor|⟨_,t,ht,l|l⟩
  · refine (nor _).mpr ⟨(prod_mem pr).mpr ⟨hx,hy⟩,?_⟩
    rintro ⟨w,wk,m⟩
    have fm := (mf.2 _ (hull.2.2.2 _ _ bs bk _ wk)).2
    exact no (.inr (.inr ⟨_,(edges _ _).mpr ⟨_,_,_,fn,bk,wk,fm⟩,(at_node fm).mpr m⟩))
  · exact la.read fn ht l hx hy fun h => no (.inl h)
  exact lb.read fn ht l hx hy fun h => no (.inr (.inl h))

theorem code (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (ma : V.mem a d) :
    ∃ A B C n, Program V i Q U A B C ∧ V.mem n V.omega ∧ Decodes V i A B C n a := by
  obtain ⟨D,r,pl⟩ := plans V i p
  obtain ⟨s,hull⟩ := pl.hull (pl.covers bi prod _ ma)
  obtain ⟨f,mf,inj⟩ := hull.2.1
  obtain ⟨A,sa,la,ra⟩ := labels (left := true) bi.1 sq cube mf inj
  obtain ⟨B,sb,lb,rb⟩ := labels (left := false) bi.1 sq cube mf inj
  obtain ⟨C,sc,edge,rank⟩ := arrows sq pl hull mf inj
  exact ⟨A,B,C,_,⟨sa,sb,sc,ra,rb,rank⟩,(mf.2 _ hull.2.2.1).1,
    encode pl prod.1 hull mf inj la lb edge⟩

end
end IU11121.Spectra.Recursive
