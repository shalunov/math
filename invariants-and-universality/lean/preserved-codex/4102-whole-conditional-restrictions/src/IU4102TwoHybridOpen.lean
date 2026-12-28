import IU4102TwoHybridProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u v l h V₀ V₁ W₀ W₁ e : V}

theorem TwoHybridPair.openChart (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (la : le l a) (hb : le h a) (st : UnequalStable w I z o N X V₀ V₁ l h)
    (mix : TwoHybridPair w a X p u v l h V₀ V₁ W₀ W₁) :
    OpenPair w I z o N X W₀ W₁ := by
  have g := st.graphs
  refine ⟨⟨mix.left.1,mix.right.1⟩,?_,?_⟩
  · intro q Y Z q' Y' Z' d qy qz qy' qz' dw word
    obtain ⟨s,r,x,y,A,B,M,T,qs,qr,rx,ry,sa,sb,xm,yt,ay,bz,my,tz⟩ :=
      mix.read chart prod g qy qz
    obtain ⟨s',r',x',y',A',B',M',T',qs',qr',rx',ry',sa',sb',xm',yt',ay',bz',my',tz'⟩ :=
      mix.read chart prod g qy' qz'
    obtain ⟨ss,rr⟩ := (prod.prefixEq _ _ _ _ _ _ _ qs qr qs' qr' dw).mp word
    obtain ⟨xx,yy⟩ := (prod.prefixEq _ _ _ _ _ _ _ rx ry rx' ry' dw).mp rr
    obtain ⟨na,nb⟩ := st.keep _ _ _ _ _ _ _ sa sb sa' sb' dw ss
    have nm := (chart.openCylinder H hw num bank xm (typed chart.fn xm').2 d).mpr ⟨x',xm',xx⟩
    have nt := (chart.openCylinder H hw num bank yt (typed chart.fn yt').2 d).mpr ⟨y',yt',yy⟩
    exact ⟨chart.hybridNear H bank (typed mix.left.1 qy).2 (typed mix.left.1 qy').2 ay my ay' my' na nm,
      chart.hybridNear H bank (typed mix.right.1 qz).2 (typed mix.right.1 qz').2 bz tz bz' tz' nb nt⟩
  intro q Y Z q' Y' Z' d qy qz qy' qz' dw closeY closeZ
  obtain ⟨s,r,x,y,A,B,M,T,qs,qr,rx,ry,sa,sb,xm,yt,ay,bz,my,tz⟩ :=
    mix.read chart prod g qy qz
  have yx := (typed mix.left.1 qy').2
  have zx := (typed mix.right.1 qz').2
  obtain ⟨A',M',ax,mx,ay',my',na,nm⟩ := chart.splitNear H ha bank la
    (typed g.1 sa).2 (typed chart.fn xm).2 yx ay my closeY
  obtain ⟨B',T',bx,tx,bz',tz',nb,nt⟩ := chart.splitNear H ha bank hb
    (typed g.2 sb).2 (typed chart.fn yt).2 zx bz tz closeZ
  obtain ⟨s₀,sy',sz'⟩ := (mix.same H hw num bank chart prod st _ _).mp ⟨q',qy',qz'⟩
  obtain ⟨b,ba,bb⟩ := st.extend _ _ _ _ _ sy' sz' ax bx
    (fun _ h f => (ay' _ h f).symm) (fun _ h f => (bz' _ h f).symm)
  obtain ⟨s',gs',ss,sa',sb'⟩ := st.reopen _ _ _ _ _ _ _ sa sb ba bb dw na nb
  obtain ⟨x',xm',xx⟩ := (chart.openCylinder H hw num bank xm mx d).mp nm
  obtain ⟨y',yt',yy⟩ := (chart.openCylinder H hw num bank yt tx d).mp nt
  obtain ⟨r',rx',ry'⟩ := prod.pair _ _ (typed chart.fn xm').1 (typed chart.fn yt').1
  obtain ⟨t,ts,tr⟩ := prod.pair _ _ gs' (typed prod.fst rx').1
  have rr := (prod.prefixEq _ _ _ _ _ _ _ rx ry rx' ry' dw).mpr ⟨xx,yy⟩
  exact ⟨t,(typed prod.fst ts).1,(prod.prefixEq _ _ _ _ _ _ _ qs qr ts tr dw).mpr ⟨ss,rr⟩,
    (mix.left.2 _ _ _ _ _ _ _ ts tr rx' sa' xm').mpr ⟨yx,ay',my'⟩,
    (mix.right.2 _ _ _ _ _ _ _ ts tr ry' sb' yt').mpr ⟨zx,bz',tz'⟩⟩

#print axioms TwoHybridPair.openChart
end IU4102.Native
