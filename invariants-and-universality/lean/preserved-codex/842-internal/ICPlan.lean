import ICTransition
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H F : V}

def bundle (z w g H D s k : V) :=
  ∃ i j p q a b c d, link g i j k ∧ reserve g H s p q ∧ reserve g H i a b ∧
    reserve g H j c d ∧ rat z w p q ∧ rat z w a b ∧ rat z w c d ∧
      coversPrice z w p q a b c d ∧ (a ≠ z → passes z w g H D z s i) ∧
      (c ≠ z → passes z w g H D w s j)
def plan (z w g H D F : V) :=
  fn F (members D) (N w) ∧ ∀ s k, G F s k → bundle z w g H D s k
def edge (z g H F l s t : V) :=
  ∃ k i j, G F s k ∧ link g i j k ∧ ((l = z ∧ t = i) ∨ (l ≠ z ∧ t = j)) ∧
    ∃ a b, reserve g H t a b ∧ a ≠ z

namespace ZF
variable (h : ZF z w)
include h

theorem leastGraph (D R : V) (total : ∀ i, e i D → ∃ j, N w j ∧ G R i j) :
    ∃ F, fn F (members D) (N w) ∧ ∀ i j, G F i j → G R i j := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,ff,pf⟩ := h.graph D w
    (fun i j => G R i j ∧ ∀ k, e k j → ¬G R i k) (by fm) (by
      intro i di
      obtain ⟨j,nj,ij,least⟩ := h.subsetLeast (G R i) (by fm) (total _ di)
      refine ⟨j,⟨nj,ij,least⟩,?_⟩
      rintro k ⟨nk,ik,pk⟩
      rcases h.tri nk nj with kj|eq|jk
      · exact (least k kj ik).elim
      · exact eq
      · exact (pk j jk ij).elim)
  exact ⟨F,ff,fun _ _ t => ((pf _ _).mp t).2.2.1⟩

theorem makePlan (co : Codec w g H) (rules : Rules z w C m g U B p q)
    (win : secondWins z w U B A T) (reg : registered z w C m g H p q U B T D) :
    ∃ F, plan z w g H D F := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨R,_,pR⟩ := h.relSet D w (bundle z w g H D) (by fm)
  obtain ⟨F,ff,pf⟩ := h.leastGraph D R (by
    intro s sd
    obtain ⟨r,a,b,rs,le,⟨i,ri,pi⟩,⟨j,rj,pj⟩⟩ := h.stateSplit co rules win reg sd
    have nat {t u v : V} (r : reserve g H t u v) : N w t := by
      obtain ⟨_,_,st⟩ := r
      exact stateNat co st
    obtain ⟨k,link'⟩ := h.linkExists co.gi (nat ri) (nat rj)
    have nk := linkNat co.gi link'
    exact ⟨k,nk,(pR _ _).mpr ⟨sd,nk,i,j,_,_,_,_,_,_,link',rs,ri,rj,
      r.ratOf,a.ratOf,b.ratOf,(h.priceSpec r a b).mpr le,pi,pj⟩⟩)
  exact ⟨F,ff,fun _ _ t => ((pR _ _).mp (pf _ _ t)).2.2⟩

omit h in
theorem reserveUnique (co : Codec w g H) (u : reserve g H s a b) (v : reserve g H s c d) :
    a = c ∧ b = d := by
  obtain ⟨_,_,u'⟩ := u
  obtain ⟨_,_,v'⟩ := v
  exact (decode co u' v').2.2

omit h in
theorem edgeUnique (co : Codec w g H) (pf : plan z w g H D F)
    (e1 : edge z g H F l s a) (e2 : edge z g H F l s b) : a = b := by
  obtain ⟨k,i,j,sk,ijk,sel,_⟩ := e1
  obtain ⟨k',i',j',sk',ijk',sel',_⟩ := e2
  rw [pf.1.unique sk' sk (pf.1.typed sk).1] at ijk'
  obtain ⟨ii,jj⟩ := linkInjective co.gi ijk' ijk
  subst i'; subst j'
  by_cases lz : l = z
  · exact ((sel.resolve_right fun u => u.1 lz).2).trans
      ((sel'.resolve_right fun u => u.1 lz).2).symm
  · exact ((sel.resolve_left fun u => lz u.1).2).trans
      ((sel'.resolve_left fun u => lz u.1).2).symm

theorem edgePass (co : Codec w g H) (pf : plan z w g H D F)
    (se : edge z g H F l s a) : passes z w g H D l s a := by
  obtain ⟨k,i,j,sk,ijk,sel,b,c,ba,bz⟩ := se
  obtain ⟨i',j',_,_,_,_,_,_,ijk',_,ri,rj,_,_,_,_,pi,pj⟩ := pf.2 _ _ sk
  obtain ⟨ii,jj⟩ := linkInjective co.gi ijk' ijk
  subst i'; subst j'
  rcases sel with ⟨rfl,rfl⟩|⟨lz,rfl⟩
  · exact pi (fun v => bz (((reserveUnique co ba ri).1).trans v))
  · obtain ⟨ed,x,y,u,v,a,b,c,d,n,j,r,s1,s2,px,pa,nj,xa,yb,yr,iff'⟩ :=
      pj (fun v => bz (((reserveUnique co ba rj).1).trans v))
    have nz : r ≠ z := fun e => h.wne (iff'.mp e)
    exact ⟨ed,x,y,u,v,a,b,c,d,n,j,r,s1,s2,px,pa,nj,xa,yb,yr,iff_of_false nz lz⟩
end ZF
end IU842
