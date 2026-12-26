import IU844FiniteGame
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b n l m W Y P A V U R F G s t code μ z d : M}
set_option maxHeartbeats 25000000
set_option maxRecDepth 6900

theorem MatrixOffer.lift (offer : MatrixOffer w b n Y R) (zf : ZF M) (hw : Omega w)
    (tb : Two b) (cb : FuncSpace w b c) (lw : l ∈ᵐ w) (fy : FuncSpace l b Y)
    (cl : ∀ V, V ∈ᵐ P → Clopen w c V) (row : MatrixRows c Y P l R) :
    ∃ L, OffersOnly w c n P L := by
  obtain ⟨a,d,q,m,W,N,F,sa,sd,qw,pow,mw,fw,nw,eq,mf,cheap⟩ := offer
  let T := fun s V => ∃ A, App F s A ∧ V ∈ᵐ P ∧ UniformAt c V l ∧ Foot Y l V A
  have dt : Internal₂ T := by
    intro α s V hs hv
    unfold T
    repeat' first | apply FO.uniformAt | apply FO.foot | in_step
  have tt : ∀ s, s ∈ᵐ W → ∃! V, T s V := by
    intro s sw
    obtain ⟨A,fa⟩ := mf.1.total sw
    obtain ⟨V,vp,un,h⟩ := (row A).1 (mf.2 s A sw fa)
    refine ⟨V,⟨A,fa,vp,un,h⟩,?_⟩
    rintro U ⟨B,fb,up,un',h'⟩
    obtain rfl := mf.1.unique fa fb
    exact h'.unique h zf hw lw cb fy (cl U up).1.1 (cl V vp).1.1 un' un
  obtain ⟨L,g,rep⟩ := zf.graphOf T W dt tt
  have supp : ∀ V, Support L V → V ∈ᵐ P := by
    rintro V ⟨s,sv⟩
    obtain ⟨_,_,_,vp,_⟩ := (rep s V).1 sv
    exact vp
  refine ⟨L,⟨a,d,q,m,b,W,N,sa,sd,qw,pow,mw,tb,fw,nw,eq,g,
    fun s V sv => cl V (supp V ⟨s,sv⟩),?_⟩,supp⟩
  intro t tc
  obtain ⟨y,my,yt⟩ := zf.initial ((cb t).1 tc) (zf.natSub hw lw)
  have yy := (fy y).2 my
  obtain ⟨J,j,r,miss,jw,ej,mul,lt⟩ := cheap y yy
  refine ⟨J,j,r,?_,jw,ej,mul,lt⟩
  intro s
  rw [miss s]
  refine and_congr_right (fun sw => ⟨?_,?_⟩)
  · rintro ⟨A,sa,ya⟩
    obtain ⟨V,vp,un,h⟩ := (row A).1 (mf.2 s A sw sa)
    exact ⟨V,(rep s V).2 ⟨sw,A,sa,vp,un,h⟩,fun tv =>
      ya ((h.mem (cl V vp).1.1 un yy tc yt).2 tv)⟩
  · rintro ⟨V,sv,tv⟩
    obtain ⟨_,A,sa,vp,un,h⟩ := (rep s V).1 sv
    exact ⟨A,sa,fun ya => tv ((h.mem (cl V vp).1.1 un yy tc yt).1 ya)⟩

theorem MatrixPrice.lift (price : MatrixPrice w b μ d l Y R) (zf : ZF M)
    (hw : Omega w) (tb : Two b) (cb : FuncSpace w b c) (fy : FuncSpace l b Y)
    (row : MatrixRows c Y P l R) : FinitePrices w c b P μ d l := by
  obtain ⟨N,W,g,t,Z,nw,dN,fw,map,tw,hz,hp⟩ := price
  obtain ⟨u,uc,tu⟩ := zf.extendTape hw nw cb tb ((fw t).1 tw)
  refine ⟨N,W,Y,g,u,Z,nw,dN,fw,fy,map,uc,?_,?_⟩
  · intro s
    rw [hz s]
    exact and_congr_right fun _ =>
      ⟨fun e => (tu.shorten dN).symm.trans e,fun e => (tu.shorten dN).trans e⟩
  · intro V vp un
    obtain ⟨A,ha⟩ := zf.sep (fun y => ∃ t, t ∈ᵐ V ∧ PrefixEq y t l) Y
      (by repeat' first | apply FO.pref | in_step)
    obtain ⟨X,xw,inj,avoid⟩ := hp A ((row A).2 ⟨V,vp,un,ha⟩)
    refine ⟨X,xw,inj,?_⟩
    intro s y v sx sy vv yv
    exact avoid s y sx sy ((ha y).2 ⟨map.1.2 s y (xw s sx) sy,v,vv,yv⟩)

theorem FiniteMatrixLemma.excludes (finite : FiniteMatrixLemma.{u}) (zf : ZF M)
    (hw : Omega w) (tb : Two b) (cb : FuncSpace w b c) : ¬ AtomicFailure w c b := by
  rintro ⟨n,P,nw,cl,no,fail⟩
  obtain ⟨μ,m,j,d,mm,mw,sj,sd,alt⟩ := finite M zf w hw b tb n nw
  obtain ⟨l,lw,bad⟩ := fail μ m j d mm mw sj sd
  obtain ⟨Y,fy⟩ := zf.mapsSpace l b
  obtain ⟨R,row⟩ := zf.rows c Y P l
  rcases alt l Y R lw fy row.sub with p|p
  · exact no (p.lift zf hw tb cb lw fy cl row)
  · exact bad (p.lift zf hw tb cb fy row)
end IU844
