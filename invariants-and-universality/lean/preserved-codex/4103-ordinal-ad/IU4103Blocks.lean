import IU4103Assembly
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}

theorem irr (H : ZF V) (x : V) : x ∉ x := fun e => asymm H e e
theorem subId (x : V) : sub x x := fun _ h => h
theorem subTrans (h : sub x y) (k : sub y z) : sub x z := fun _ a => k _ (h _ a)
theorem subEq (H : ZF V) (h : sub x y) (k : sub y x) : x = y :=
  ext H fun i => ⟨h i,k i⟩
theorem ordLe (h : ord y) (l : le x y) : ord x :=
  l.elim (ordMember h) (fun e => e.symm ▸ h)
theorem leSub (H : ZF V) (ox : ord x) (oy : ord y) (h : sub x y) : le x y :=
  (compareOrd H ox oy).elim id fun k => (irr H y (h y k)).elim
theorem included (H : ZF V) (ox : ord x) (oy : ord y) (h : x ∉ y) : sub y x := by
  rcases compareOrd H ox oy with (xy|e)|yx
  · exact (h xy).elim
  · subst x; exact subId _
  · exact ox.1 _ yx
theorem disjointLe (H : ZF V) (l : sub x y) : y ∉ x := fun h => irr H y (l y h)
theorem supEq (H : ZF V) (h : sup j s x) (k : sup j s y) : x = y :=
  ext H fun r => (h r).trans (k r).symm
theorem supBound (h : sup j s x) (b : boundedOn j s y) : sub x y := by
  intro z hz
  obtain ⟨i,l,si,il,m⟩ := (h z).mp hz
  exact b _ _ si il _ m
theorem boundSup (h : sup j s x) : boundedOn j s x :=
  fun i l si il z k => (h z).mpr ⟨i,l,si,il,k⟩
theorem graphWiden {A B D : V → Prop} (g : graph j A B) (h : ∀ y, B y → D y) :
    graph j A D := by
  refine ⟨?_,g.2⟩
  intro q hq
  obtain ⟨l,r,hl,hr,k⟩ := g.1 q hq
  exact ⟨l,r,hl,h _ hr,k⟩
theorem vWide {θ : V} (ha : ord a) (ta : le t a) (g : vector j θ t) : vector j θ a :=
  graphWiden g fun _ k => leTrans ha k ta
theorem vNarrow {θ : V} (H : ZF V) (ha : ord a) (ht : ord t) (g : vector j θ a)
    (b : boundedOn j θ t) : vector j θ t := by
  refine ⟨?_,g.2⟩
  intro p hp
  obtain ⟨x,y,hx,hy,q⟩ := g.1 p hp
  exact ⟨x,y,hx,leSub H (ordLe ha hy) ht (b x y hx ⟨p,hp,q⟩),q⟩
theorem graphEq (H : ZF V) {A B D : V → Prop} (g : graph j A B) (f : graph k A D)
    (e : ∀ x y : V, val j x y ↔ val k x y) : j = k := by
  have subG {J K : V} {X Y : V → Prop} (l : graph J X Y)
      (m : ∀ x y, val J x y → val K x y) : sub J K := by
    intro p hp
    obtain ⟨x,y,_,_,xy⟩ := l.1 p hp
    obtain ⟨q,hq,r⟩ := m x y ⟨p,hp,xy⟩
    exact pairEq H r xy ▸ hq
  exact subEq H (subG g fun x y => (e x y).mp) (subG f fun x y => (e x y).mpr)

theorem initialTail (H : ZF V) (ha : ord a) (vz : void z) : tail z a a := by
  obtain ⟨f,g,r⟩ := makeGraph (A:=el a) (B:=fun i => i ∈ a ∧ i ∉ z) H
    ⟨a,fun _ => Iff.rfl⟩ (fun x y => y = x)
    (ex (both (pairF 1 2 0) (.eq 0 2))) (fun _ => a)
    (by intros; simp only [exS,andS,pairS,sat,push])
    (fun _ _ h e => ⟨e.symm ▸ h,vz _⟩) (fun x _ => ⟨x,fun _ => Iff.rfl⟩)
  refine ⟨ha,f,g,fun i hi _ => ⟨i,(r _ _).mpr ⟨hi,rfl⟩⟩,?_⟩
  intro i j x y ix jy
  rw [((r i x).mp ix).2,((r j y).mp jy).2]

theorem lengthLe (H : ZF V) (ha : ord a) (r : tail x a d) : le d a := by
  obtain ⟨_,⟨z,_,vz⟩,_⟩ := H.2.2.1
  exact tailAntitone H (fun i hi => (vz i hi).elim) r (initialTail H ha vz)

theorem lastSegment (H : ZF V) (hv : ord v) (hb : ord b) (xb : sub x b) (_bv : sub b v)
    (big : tail x v d) (pre : tail x b r) (end' : tail b v e) : tail r d e := by
  obtain ⟨od,f,g,s,m⟩ := big
  have cut (i y : V) (iy : val f i y) : i ∈ r ↔ y ∈ b := by
    obtain ⟨_,yv,yx⟩ := typed g iy
    have oi := restrictTail H hv od g s m iy
    have oy := ordMember hv yv
    refine ⟨fun h => ?_,fun h => shorter H hb h yx oi pre⟩
    rcases compareOrd H oy hb with (yb|eq)|by'
    · exact yb
    · subst y; exact (irr H r (tailUnique H oi pre ▸ h)).elim
    · exact (asymm H h (shorter H oy by' (disjointLe H xb) pre oi)).elim
  obtain ⟨u,ou,k,l,o⟩ := tailExists H r od
  obtain ⟨j,hj,p⟩ := makeGraph (A:=el u) (B:=fun y => y ∈ v ∧ y ∉ b) H
    ⟨u,fun _ => Iff.rfl⟩ (fun i y => ∃ z, val k i z ∧ val f z y)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 0 1)))))
    (push k (fun _ => f)) (by intros; simp only [exS,andS,pairS,valS,push]) (by
      rintro i y _ ⟨z,iz,zy⟩
      exact ⟨(typed g zy).2.1,fun yb => (typed l iz).2.2 ((cut _ _ zy).mpr yb)⟩) (by
      intro i hi
      obtain ⟨z,iz⟩ := total l hi
      obtain ⟨y,zy⟩ := total g (typed l iz).2.1
      refine ⟨y,fun a => ⟨fun ⟨w,iw,wa⟩ => ?_,fun e => ⟨z,iz,e.symm ▸ zy⟩⟩⟩
      have eq := unique l iw iz
      subst w; exact unique g wa zy)
  have ueq : tail b v u := by
    refine ⟨ou,j,hj,?_,?_⟩
    · intro y yv yb
      obtain ⟨z,zy⟩ := s _ yv (fun yx => yb (xb _ yx))
      obtain ⟨i,iz⟩ := o.1 z (typed g zy).1 (fun zr => yb ((cut _ _ zy).mp zr))
      exact ⟨i,(p _ _).mpr ⟨(typed l iz).1,z,iz,zy⟩⟩
    · intro a c y z ay cz
      obtain ⟨_,i,ai,iy⟩ := (p _ _).mp ay
      obtain ⟨_,q,cq,qz⟩ := (p _ _).mp cz
      exact (o.2 _ _ _ _ ai cq).trans (m _ _ _ _ iy qz)
  have eq := tailUnique H ueq end'
  exact eq ▸ (show tail r d u from ⟨ou,k,l,o⟩)

theorem lengthMono (H : ZF V) (ox : ord x) (hv : ord v) (hb : ord b) (bv : sub b v)
    (big : tail x v d) (pre : tail x b r) : le r d := by
  rcases compareOrd H pre.1 big.1 with l|l
  · exact l
  by_cases bx : b ∈ x
  · have trX : sub b x := ox.1 _ bx
    exact (reverseTail trX pre _ l).elim
  rcases compareOrd H hb hv with (p|p)|p
  · exact (asymm H l (shorter H hv p bx pre big)).elim
  · subst b; exact .inr (tailUnique H pre big)
  · exact (irr H v (bv _ p)).elim

theorem extendPlateau (H : ZF V) (ox : ord x) (oy : ord y) (ob : ord b)
    (ov : ord v) (xb : sub x b) (yb : sub y b) (bv : sub b v)
    (rx : tail x b r) (ry : tail y b r) (d' : tail x v d) : tail y v d := by
  obtain ⟨e,l⟩ := tailExists H b ov
  obtain ⟨k,hk⟩ := tailExists H y ov
  have p := lastSegment H ov ob xb bv d' rx l
  have q := lastSegment H ov ob yb bv hk ry l
  have rd := subOfLe d'.1 (lengthMono H ox ov ob bv d' rx)
  have rk := subOfLe hk.1 (lengthMono H oy ov ob bv hk ry)
  rcases compareOrd H hk.1 d'.1 with (kd|kd)|dk
  · exact (irr H _ (shorter H d'.1 kd (disjointLe H rk) q p)).elim
  · exact kd ▸ hk
  · exact (irr H _ (shorter H hk.1 dk (disjointLe H rd) p q)).elim
end IU4103
