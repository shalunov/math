import IU4102SuccessorPrefixPacking
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem familyPast {F R B : V} {D : V → Prop} (gf : fam F D) (p : past F B R) :
    fam R (fun i => i ∈ B ∧ D i) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨_,i,iB,y,p'⟩ := (p x).mp hx
    exact ⟨i,y,⟨iB,(typed gf ⟨x,((p x).mp hx).1,p'⟩).1⟩,trivial,p'⟩
  · rintro k ⟨kB,kD⟩
    obtain ⟨y,hy⟩ := gf.2 k kD
    exact ⟨y,fun v => (valPast p).trans ((and_iff_right kB).trans (hy v))⟩

theorem ladderSameAt {L L' i E x y : V} (h : ∀ k j, rel L i k j ↔ rel L' i k j) :
    same L E i x y ↔ same L' E i x y := by
  simp only [same,h]

theorem ladderCodeAt {w L L' i C f : V} (h : ∀ k j, rel L i k j ↔ rel L' i k j) :
    code w L C i f ↔ code w L' C i f := by
  simp only [code,h]

/-- Restrict the actual tower to a lower top rank. The new graphs
literally agree with the old graphs at every retained rank, including
the stage zero code versus the separate singleton quotient row. -/
theorem actualInitialTower (H : ZF V) {w a b L C E Q : V} (ha : ord a) (ba : le b a)
    (old : tower w a L C E Q) (lad : ladder w a L) :
    ∃ L' C' E' Q', ladder w b L' ∧ tower w b L' C' E' Q' ∧
      (∀ i s t, le i b → (rel L' i s t ↔ rel L i s t)) ∧
      (∀ i x, le i b → (row C' i x ↔ row C i x)) ∧
      (∀ i x y, le i b → (rel E' i x y ↔ rel E i x y)) ∧
      ∀ i x, le i b → (row Q' i x ↔ row Q i x) := by
  obtain ⟨B,sB⟩ := adjunction H b b
  obtain ⟨L',pl⟩ := pastExists H L B
  obtain ⟨C',pc⟩ := pastExists H C B
  obtain ⟨E',pe⟩ := pastExists H E B
  obtain ⟨Q',pq⟩ := pastExists H Q B
  have cut (D : V → Prop) (h : ∀ i, le i b → D i) :
      (fun i => i ∈ B ∧ D i) = (fun i => le i b) := funext fun i => propext
    ⟨fun a => (sB i).mp a.1,fun p => ⟨(sB i).mpr p,h i p⟩⟩
  have cutL : (fun i => i ∈ B ∧ le i a ∧ lim i) = (fun i => le i b ∧ lim i) :=
    funext fun i => propext ⟨fun ⟨iB,_,li⟩ => ⟨(sB i).mp iB,li⟩,
      fun ⟨ib,li⟩ => ⟨(sB i).mpr ib,leTrans ha ib ba,li⟩⟩
  have lf : ladder w b L' :=
    ⟨cutL ▸ familyPast lad.1 pl,fun i r ir => lad.2 i r ((valPast pl).mp ir).2⟩
  have sameVal {F F' : V} (h : past F B F') (i x : V) (ib : le i b) :
      val F' i x ↔ val F i x := (valPast h).trans (and_iff_right ((sB i).mpr ib))
  have rc (i x : V) (ib : le i b) := rowReplace (fun v => sameVal pc i v ib) x
  have re (i x : V) (ib : le i b) := rowReplace (fun v => sameVal pe i v ib) x
  have rq (i x : V) (ib : le i b) := rowReplace (fun v => sameVal pq i v ib) x
  have rl (i s t : V) (ib : le i b) := relReplace (fun v => sameVal pl i v ib) s t
  have ee (i x y : V) (ib : le i b) := relReplace (fun v => sameVal pe i v ib) x y
  have dom := cut (fun i => le i a) (fun _ ib => leTrans ha ib ba)
  refine ⟨L',C',E',Q',lf,⟨dom ▸ familyPast old.1 pc,dom ▸ familyPast old.2.1 pe,
    dom ▸ familyPast old.2.2.1 pq,?_⟩,rl,rc,ee,rq⟩
  intro i ib
  have ia := leTrans ha ib ba
  have below (j : V) (ji : j ∈ i) : le j b := .inl (subOfLe (leOrd ha ba) ib j ji)
  have codeEq (x : V) : code w L' C' i x ↔ code w L C i x :=
    (ladderCodeAt (fun s t => rl i s t ib)).trans
      (codePastIff lad (fun j ji y => rc j y (below j ji)))
  have sameEq (x y : V) : same L' E' i x y ↔ same L E i x y :=
    (ladderSameAt (fun s t => rl i s t ib)).trans
      (samePastIff lad (fun j ji u v => ee j u v (below j ji)))
  obtain ⟨oc,oe,oq⟩ := old.2.2.2 i ia
  refine ⟨fun x => (rc i x ib).trans ((oc x).trans (codeEq x).symm),?_,?_⟩
  · intro x
    refine (re i x ib).trans ((oe x).trans ⟨?_,?_⟩)
    · rintro ⟨u,v,h,k,p,s⟩
      exact ⟨u,v,(rc i u ib).mpr h,(rc i v ib).mpr k,p,(sameEq u v).mpr s⟩
    · rintro ⟨u,v,h,k,p,s⟩
      exact ⟨u,v,(rc i u ib).mp h,(rc i v ib).mp k,p,(sameEq u v).mp s⟩
  · intro x
    refine (rq i x ib).trans ((oq x).trans (or_congr_right ?_))
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨u,h,hs⟩
      exact ⟨u,(rc i u ib).mpr h,fun y => (hs y).trans
        (and_congr (rc i y ib).symm (ee i u y ib).symm)⟩
    · rintro ⟨u,h,hs⟩
      exact ⟨u,(rc i u ib).mp h,fun y => (hs y).trans (and_congr (rc i y ib) (ee i u y ib))⟩

end IU4102.Native
