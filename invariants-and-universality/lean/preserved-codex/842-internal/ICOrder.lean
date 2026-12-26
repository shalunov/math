import ICRational
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n p q r s t u v : V}
namespace ZF
variable (h : ZF z w)
include h

theorem zeroSum (ni : N w i) : nsum z w z i i := by
  have : Nonempty V := ⟨z⟩
  exact h.induct (fun i => nsum z w z i i) (by fm)
    (h.sumZero h.zero) (fun _ _ _ ab ih => h.sumStep ih ab ab) i ni

theorem sumLt (ni : N w i) (_nj : N w j) (nk : N w k)
    (jk : e j k) (sj : nsum z w i j p) (sk : nsum z w i k q) : e p q := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun k => ∀ q, e j k → nsum z w i k q → e p q) (by fm)
    (fun _ jz => (h.empty _ jz).elim) ?_ k nk q jk sk
  intro a b na ab ih v jb sv
  obtain ⟨r,sr,_⟩ := h.sumExists ni na
  obtain ⟨u,_,ru⟩ := h.next sr.1
  rw [h.sumUnique sv (h.sumStep sr ab ru)]
  rcases (ab _).mp jb with ja|rfl
  · exact (ru p).mpr (.inl (ih r ja sr))
  · exact (ru p).mpr (.inr (h.sumUnique sj sr))

theorem sumGrow (ni : N w i) (nj : N w j) (jz : j ≠ z)
    (sj : nsum z w i j p) : e i p :=
  h.sumLt ni h.zero nj ((h.zeroLe nj).resolve_right jz) (h.sumZero ni) sj

theorem prodSwap (p : nprod w i j k) : nprod w j i k := by
  have : Nonempty V := ⟨z⟩
  let P := fun (a b : V) => ∃ x y, op x y a ∧ op y x b
  obtain ⟨g,fg,pg⟩ := h.assignOn (h.namedBox j i) P (by fm) (box i j) (by
    rintro a ⟨x,y,_,_,o⟩
    obtain ⟨b,o'⟩ := h.opExists y x
    refine ⟨b,⟨x,y,o,o'⟩,?_⟩
    rintro c ⟨u,v,ua,vc⟩
    rw [(opUnique ua o).1,(opUnique ua o).2] at vc
    exact h.opSingle vc o') (by
    rintro a b ⟨x,y,xj,yi,o⟩ ⟨u,v,ua,vb⟩
    rw [(opUnique ua o).1,(opUnique ua o).2] at vb
    exact ⟨y,x,yi,xj,vb⟩)
  refine ⟨p.1,h.equipTrans (h.namedBox j i) (Y := box i j) ⟨g,⟨fg,?_⟩,?_⟩ p.2⟩
  · intro a b c ac bc
    obtain ⟨x,y,xa,yc⟩ := ((pg _ _).mp ac).2
    obtain ⟨u,v,ub,vc⟩ := ((pg _ _).mp bc).2
    rw [(opUnique vc yc).1,(opUnique vc yc).2] at ub
    exact h.opSingle xa ub
  · rintro b ⟨x,y,xi,yj,o⟩
    obtain ⟨a,o'⟩ := h.opExists y x
    exact ⟨a,(pg _ _).mpr ⟨⟨y,x,yj,xi,o'⟩,y,x,o',o⟩⟩

theorem prodLt (ni : N w i) (iz : i ≠ z) (nk : N w k)
    (jk : e j k) (sj : nprod w i j p) (sk : nprod w i k q) : e p q := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun k => ∀ q, e j k → nprod w i k q → e p q) (by fm)
    (fun _ jz => (h.empty _ jz).elim) ?_ k nk q jk sk
  intro a b na ab ih v jb sv
  obtain ⟨r,sr,_⟩ := h.prodExists ni na
  obtain ⟨u,su,_⟩ := h.sumExists sr.1 ni
  rw [h.prodUnique sv (h.prodStep ni sr ab su)]
  have ru := h.sumGrow sr.1 ni iz su
  rcases (ab _).mp jb with ja|rfl
  · exact h.transNat su.1 r ru p (ih r ja sr)
  · exact h.prodUnique sr sj ▸ ru

theorem prodOne (ni : N w i) (sj : succ z j) : nprod w i j i :=
  h.prodStep ni (h.prodZero i) sj (h.zeroSum ni)

theorem prodLower (ni : N w i) (nj : N w j) (jz : j ≠ z)
    (p : nprod w i j k) : sub i k := by
  by_cases iz : i = z
  · subst i; exact fun _ a => (h.empty _ a).elim
  obtain ⟨a,_,sa⟩ := h.next h.zero
  rcases h.succLe nj sa ((h.zeroLe nj).resolve_right jz) with aj|rfl
  · exact h.transNat p.1 i (h.prodLt ni iz nj aj (h.prodOne ni sa) p)
  · exact h.prodUnique (h.prodOne ni sa) p ▸ sub.refl i

theorem posEntry (cx : cut z w x) (nx : x ≠ z) (na : N w a) :
    ∃ b, rat z w a b ∧ G x a b := by
  obtain ⟨p,px⟩ := h.inhabited nx
  obtain ⟨i,j,ni,nj,o⟩ := cx.1 p px
  obtain ⟨c,d,cd,lt⟩ := (cx.2.2 i j ⟨ni,nj⟩).mp ⟨p,px,o⟩
  obtain ⟨nc,nd,_⟩ := cx.1.typed cd
  have cz : c ≠ z := by
    obtain ⟨_,_,_,⟨_,_,uc,_,_⟩,_⟩ := lt
    exact h.neZero uc
  obtain ⟨m,pm,_⟩ := h.prodExists na nd
  obtain ⟨b,nb,sb⟩ := h.next pm.1
  have mb := (sb m).mpr (.inr rfl)
  have rb : rat z w a b := ⟨na,nb,h.neZero mb⟩
  obtain ⟨r,pr,_⟩ := h.prodExists nc nb
  exact ⟨b,rb,(h.cut_iff_rounded.mp cx).2.2.1 _ _ _ _ rb cd
    ⟨m,r,pm,pr,h.prodLower nb nc cz (h.prodSwap pr) _ mb⟩⟩

theorem noAbsorption (cy : cut z w y) (p : plus z w x y x) : y = z := by
  have : Nonempty V := ⟨z⟩
  by_contra ny
  have cx := p.1
  obtain ⟨j,nj,sj⟩ := h.next h.zero
  obtain ⟨k,nk,sk⟩ := h.next nj
  obtain ⟨m,⟨_,nm,mz⟩,km⟩ := h.posEntry cy ny nk
  obtain ⟨a,b,⟨na,nb,bz⟩,no⟩ := cx.2.1
  have zero : G x z m := by
    obtain ⟨r,pr,_⟩ := h.prodExists nk nm
    have mr := h.prodLower nm nk (h.neZero ((sk _).mpr (.inr rfl))) (h.prodSwap pr)
    have zr := mr z ((h.zeroLe nm).resolve_right mz)
    have t := (h.cut_iff_rounded.mp cy).2.2.1 _ _ _ _ ⟨h.zero,nm,mz⟩ km
      ⟨z,r,h.prodSwap (h.prodZero m),pr,zr⟩
    exact (p.2 _ _ ⟨h.zero,nm,mz⟩).mpr (.inr (.inl t))
  have alln := h.induct (fun i => G x i m) (by fm) zero (by
    intro i v ni iv im
    obtain ⟨r,pr,_⟩ := h.prodExists nm ni
    obtain ⟨s,ps,_⟩ := h.prodExists nm nk
    obtain ⟨t,st,_⟩ := h.sumExists pr.1 nm
    obtain ⟨u,su,_⟩ := h.sumExists pr.1 ps.1
    have ms := h.prodLt nm mz nk ((sk _).mpr (.inr rfl)) (h.prodOne nm sj) ps
    have tu := h.sumLt pr.1 nm ps.1 ms st su
    exact ((h.plus_iff_cutSum cx cy).mp p).2 _ _ ⟨h.nextMem ni iv,nm,mz⟩ |>.mpr
      (.inr (.inr ⟨i,k,m,im,km,t,r,s,u,h.prodSwap (h.prodStep nm pr iv st),
        h.prodSwap pr,h.prodSwap ps,su,tu⟩)))
  obtain ⟨r,pr,_⟩ := h.prodExists na nm
  obtain ⟨t,nt,rt⟩ := h.next pr.1
  obtain ⟨u,pu,_⟩ := h.prodExists nt nb
  exact no ((h.cut_iff_rounded.mp cx).2.2.1 _ _ _ _ ⟨na,nb,bz⟩ (alln t nt)
    ⟨r,u,pr,pu,h.prodLower nt nb bz pu r ((rt _).mpr (.inr rfl))⟩)
end ZF
end IU842
