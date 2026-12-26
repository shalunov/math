import ICOffer
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k n m f g p q u v t s U B A T C : V}

/-- The two offered numerators have possibly different denominators. -/
def coversPrice (z w p q a b c d : V) :=
  ∃ l r t s u v, nprod w a d l ∧ nprod w c b r ∧ nsum z w l r t ∧
    nprod w b d s ∧ nprod w p s u ∧ nprod w t q v ∧ sub u v

def correctPrice (z w g p q x y n i l r : V) :=
  ∃ h k a b c d, pending z w g p q x y n h k ∧ rawOffer z w g i a b c d ∧
    (a = z ∨ G l a b) ∧ (c = z ∨ G r c d) ∧ coversPrice z w h k a b c d

def bitMatch (z i y a : V) := ∀ j, e j i → (e j a ↔ ∃ b, G y j b ∧ b ≠ z)
def prices (z _w C m y n l r : V) :=
  ∃ x a b j u v, bitMatch z n y x ∧ twoSides C n x a b ∧ succ n j ∧
    cyl C j a u ∧ cyl C j b v ∧ G m u l ∧ G m v r
def permittedBid (z w C m g p q h i : V) :=
  ∃ n x y l r, N w n ∧ seq w n x ∧ seq w n y ∧ op x y h ∧ prices z w C m y n l r ∧
    correctPrice z w g p q x y n i l r
def bidTable (z w C m g p q U : V) :=
  ∀ n x y i, N w n → seq w n x → seq w n y → N w i →
    (allowed U x y i ↔ ∃ l r, prices z w C m y n l r ∧ correctPrice z w g p q x y n i l r)

namespace ZF
variable (h : ZF z w)
include h
theorem priceSpec (p a b : Q h) :
    coversPrice z w p.n.val p.d.val a.n.val a.d.val b.n.val b.d.val ↔ p ≤ a+b := by
  constructor
  · rintro ⟨l,r,t,s,u,v,hl,hr,ht,hs,hu,hv,le⟩
    rw [h.prodUnique hl (NN.mul a.n b.d),h.prodUnique hr (NN.mul b.n a.d)] at ht
    rw [h.sumUnique ht (NN.add _ _)] at hv
    rw [h.prodUnique hs (NN.mul a.d b.d)] at hu
    rw [h.prodUnique hu (NN.mul p.n _),h.prodUnique hv (NN.mul _ p.d)] at le
    exact le
  · exact fun le => ⟨_,_,_,_,_,_,NN.mul a.n b.d,NN.mul b.n a.d,
      NN.add (a.n*b.d) (b.n*a.d),NN.mul a.d b.d,NN.mul p.n (a.d*b.d),
      NN.mul (a.n*b.d+b.n*a.d) p.d,le⟩

theorem bidExists (C m g p q : V) : ∃ U, bidTable z w C m g p q U := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := h.historySet
  obtain ⟨D,hD⟩ := h.product H H
  obtain ⟨U,_,sU⟩ := h.relSet D w (permittedBid z w C m g p q) (by fm)
  refine ⟨U,?_⟩
  intro n x y i nn fx fy ni
  constructor
  · rintro ⟨v,o,vi⟩
    obtain ⟨k,a,b,l,r,_,fa,fb,o',hp,hc⟩ := ((sU _ _).mp vi).2.2
    obtain ⟨ax,by'⟩ := opUnique o' o
    subst a; subst b
    have kn := h.seqLen fa fx
    subst k
    exact ⟨l,r,hp,hc⟩
  · rintro ⟨l,r,hp,hc⟩
    obtain ⟨v,o⟩ := h.opExists x y
    have vd := (hD _).mpr ⟨x,y,(hH _).mpr ⟨n,nn,fx⟩,(hH _).mpr ⟨n,nn,fy⟩,o⟩
    exact ⟨v,o,(sU _ _).mpr ⟨vd,ni,n,x,y,l,r,nn,fx,fy,o,hp,hc⟩⟩

omit h in
theorem matchesAgree (a' : bitMatch z n y a) (b' : bitMatch z n y b) : agrees n a b :=
  fun j jn => (a' j jn).trans (b' j jn).symm

theorem pricesUnique {a b c d : V} (lm : law z w (bor w C) m)
    (ab : prices z w C m y n a b) (cd : prices z w C m y n c d) : a = c ∧ b = d := by
  obtain ⟨x,l,r,j,u,v,hx,⟨_,_,xl,xr,nl,nr⟩,nj,cu,cv,ua,vb⟩ := ab
  obtain ⟨x',l',r',j',u',v',hx',⟨_,_,xl',xr',nl',nr'⟩,nj',cu',cv',uc,vd⟩ := cd
  have jj := h.uniqueSucc nj nj'
  subst j'
  have xx' := matchesAgree hx hx'
  have ll : agrees j l l' := by
    intro i ij
    rcases (nj _).mp ij with hin|rfl
    · exact ((xl.symm.trans xx').trans xl') i hin
    · exact iff_of_false nl nl'
  have rr : agrees j r r' := by
    intro i ij
    rcases (nj _).mp ij with hin|rfl
    · exact ((xr.symm.trans xx').trans xr') i hin
    · exact iff_of_true nr nr'
  have cylEq {a b c d : V} (ca : cyl C j a c) (cb : cyl C j b d)
      (ab : agrees j a b) : c = d := h.ext fun t => by
    rw [ca,cb]
    exact and_congr_right fun _ => ⟨ab.symm.trans,ab.trans⟩
  rw [← cylEq cu cu' ll] at uc
  rw [← cylEq cv cv' rr] at vd
  exact ⟨lm.1.unique ua uc (lm.1.typed ua).1,lm.1.unique vb vd (lm.1.typed vb).1⟩

theorem bidSpec (ig : inj g (box w w) (N w)) (lm : law z w (bor w C) m)
    (tab : bidTable z w C m g p q U) (nn : N w n) (px : seq w n x) (py : seq w n y)
    (pr : prices z w C m y n u v) {r a b : Q h}
    (pend : pending z w g p q x y n r.n.val r.d.val) (offer : offerCode g a b i) :
    allowed U x y i ↔ pays u v r a b := by
  have raw : rawOffer z w g i a.n.val a.d.val b.n.val b.d.val :=
    ⟨a.ratOf,b.ratOf,offer⟩
  rw [tab _ _ _ _ nn px py (h.offerNat ig offer)]
  constructor
  · rintro ⟨l,t,pt,c,d,a',b',u',v',pd,oc,ok,ok',le⟩
    obtain ⟨eq,eq'⟩ := h.pricesUnique lm pt pr
    subst l; subst t
    obtain ⟨ec,ed⟩ := h.pendingUnique ig px py pd pend
    obtain ⟨ea,eb,eu,ev⟩ := rawUnique ig oc raw
    subst c; subst d; subst a'; subst b'; subst u'; subst v'
    exact ⟨ok.imp_left (fun e => NN.ext e),ok'.imp_left (fun e => NN.ext e),
      (h.priceSpec _ _ _).mp le⟩
  · rintro ⟨au,bv,le⟩
    exact ⟨u,v,pr,_,_,_,_,_,_,pend,raw,au.imp_left (congrArg NN.val),
      bv.imp_left (congrArg NN.val),(h.priceSpec _ _ _).mpr le⟩
end ZF
end IU842
