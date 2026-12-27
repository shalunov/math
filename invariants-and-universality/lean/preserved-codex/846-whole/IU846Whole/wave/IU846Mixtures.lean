import IU846ScaledLaw

/-! The affine law is specified pointwise on every internal event.
All coefficients, products and sums are codes in the original structure. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (Mass)
namespace IU846.Weight
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P Q W X Y S D B u v s w m : M}

def affine (d : Data M) (N P Q w u v D : M) :=
  d.prob d.Y D ∧ ∀ A n p q r,
    ap N A n → ap P A p → ap Q A q → ap D A r →
      ∃ x y z t, product d n w x ∧ product d p u y ∧ product d q v z ∧
        d.plus y z t ∧ d.plus x t r

theorem complement (h : d.Inputs K) (ns : d.num s) (bound : le s d.I) :
    ∃! w, d.plus w s d.I := by
  obtain ⟨S,ms,_⟩ := matchExists h ns
  let b : Money h.zf := ⟨S,ms.2.1⟩
  have mi := matchOne h (Mass.isOne (h := zf842 h.zf))
  have low : b ≤ 1 := (matchOrder h ms mi).mp bound
  obtain ⟨c,bc⟩ := cashSub h.zf b 1 low
  obtain ⟨w,mw,_⟩ := matchBack h c.ok
  have plus : d.plus s w d.I := (matchPlus h ms mw mi).mpr
    (by have eq := Mass.sum b c; rw [bc] at eq; exact eq)
  exact ⟨w,swapAdd h plus,fun _ other => plusCancel h (swapAdd h other) plus⟩

theorem affineUnique (h : d.Inputs K) (pn : d.prob d.Y N) (pp : d.prob d.Y P)
    (pq : d.prob d.Y Q) (a : affine d N P Q w u v D) (b : affine d N P Q w u v B) :
    D = B := by
  have eq {A r t : M} (ar : ap D A r) (bt : ap B A t) : r = t := by
    have ay := (apTyped a.1.1.1.1 ar).1
    obtain ⟨n,_,an⟩ := Data.finite.val (d := d) pn.1 ay
    obtain ⟨p,_,ap'⟩ := Data.finite.val (d := d) pp.1 ay
    obtain ⟨q,_,aq⟩ := Data.finite.val (d := d) pq.1 ay
    obtain ⟨x,y,z,c,nx,py,qz,yz,xc⟩ := a.2 _ _ _ _ _ an ap' aq ar
    obtain ⟨x',y',z',c',nx',py',qz',yz',xc'⟩ := b.2 _ _ _ _ _ an ap' aq bt
    obtain rfl := productUnique h nx nx'
    obtain rfl := productUnique h py py'
    obtain rfl := productUnique h qz qz'
    obtain rfl := plusUnique h yz yz'
    exact plusUnique h xc xc'
  apply graphExt h.zf a.1.1.1.1 b.1.1.1.1
  intro A r
  constructor
  · intro ar
    obtain ⟨_,_,bt⟩ := Data.finite.val (d := d) b.1.1 (apTyped a.1.1.1.1 ar).1
    exact (eq ar bt).symm ▸ bt
  · intro bt
    obtain ⟨_,_,ar⟩ := Data.finite.val (d := d) a.1.1 (apTyped b.1.1.1.1 bt).1
    exact eq ar bt ▸ ar

theorem construct (h : d.Inputs K) (pn : d.prob d.Y N) (pp : d.prob d.Y P)
    (pq : d.prob d.Y Q) (uv : d.plus u v s) (ws : d.plus w s d.I) :
    ∃ D W X Y S, affine d N P Q w u v D ∧ multiple d N w W ∧
      multiple d P u X ∧ multiple d Q v Y ∧ Components d N P Q D W X Y S u v ∧
      ap W d.Y w := by
  obtain ⟨W,mw,aw,ww⟩ := scaledLaw h pn ws.1
  obtain ⟨X,mx,ax,xu⟩ := scaledLaw h pp uv.1
  obtain ⟨Y,my,ay,yv⟩ := scaledLaw h pq uv.2.1
  obtain ⟨S,ls,xy⟩ := addLaws h mx.1 my.1
  obtain ⟨D,ld,total⟩ := addLaws h mw.1 ls
  obtain ⟨r,_,sr⟩ := ls.val (subRefl d.Y)
  obtain rfl := plusUnique h uv (xy _ _ _ _ xu yv sr)
  obtain ⟨a,_,da⟩ := ld.val (subRefl d.Y)
  have di := plusUnique h (total _ _ _ _ ww sr da) ws
  refine ⟨D,W,X,Y,S,⟨⟨ld,di ▸ da⟩,?_⟩,mw,mx,my,
    ⟨mw.1,mx.1,my.1,ls,aw,ax,ay,xu,yv,xy,total⟩,ww⟩
  intro A n p q r an ap' aq ar
  have ad := (apTyped ld.1.1 ar).1
  obtain ⟨x,_,wx⟩ := mw.1.val ad
  obtain ⟨y,_,xy'⟩ := mx.1.val ad
  obtain ⟨z,_,yz⟩ := my.1.val ad
  obtain ⟨t,_,st⟩ := ls.val ad
  exact ⟨x,y,z,t,mw.2 _ _ _ an wx,mx.2 _ _ _ ap' xy',my.2 _ _ _ aq yz,
    xy _ _ _ _ xy' yz st,total _ _ _ _ wx st ar⟩

end IU846.Weight
