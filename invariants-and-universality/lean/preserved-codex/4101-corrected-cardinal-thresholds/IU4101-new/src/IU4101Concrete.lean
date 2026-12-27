import IU4101Grid
import IU4102ActualCrossLadders
import IU4102ActualUpperUniverse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- A single actual addressed space, its literal evaluator, rank kernels,
and the complete upper maps. All entries are constructed below. -/
structure Raw (w a L C E Q X B R : V) : Prop where
  lad : ladder w a L
  tw : tower w a L C E Q
  spaced : SpacedLadders w a L
  dom : ∀ i, le i a → lim i → ∀ k, LadderDomain L i k ↔ k ∈ w
  raw : ∀ D, D ∈ X ↔ RawAddressData w a D
  basis : Basic w X B
  coords : ∃ I S z u v t, CoordinatePlan w a I S z u v t ∧
    ∀ j U, val B j U ↔ j ∈ w ∧ IndexedRawCylinder X I S z u v t j U
  ranks : fam R (el a)
  layout : ∃ W P A G K M F', PhysicalWordBijections w a L W ∧
    RawAddressLayout w a L W P ∧ fam F' (el X) ∧
    (∀ D J, val F' D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) ∧
    (∀ j D U, le j a → D ∈ X → U ∈ X →
        (meet R j D U ↔ ∀ i, i ∈ j → EvaluatedMatch F' E i D U)) ∧
    ∀ j, le j a → ∃ g, PrefixUpperCode X C E F' j g

theorem makeRaw (H : ZF V) {w a : V} (hw : omega w) (ad : AD w) (ha : ord a)
    (cnt : emb (el a) (el w)) : ∃ L C E Q X B R, Raw w a L C E Q X B R := by
  obtain ⟨L,C,E,Q,W,P,X,A,G,K,M,F',_,R,_,_,l,sp,⟨z,_,zz,t⟩,tw,words,layout,hX,hf,ef,
    _,hr,_,_,cuts,_⟩ := actualAddressUniverse H hw ad ha cnt
  obtain ⟨B,I,S,z',u,v,t',base,co,read'⟩ := actualRawBasic H hw ad cnt hX
  have dom := allTripleOmegaSlots H hw ha l zz t
  exact ⟨L,C,E,Q,X,B,R,l,tw,sp,dom,hX,base,⟨I,S,z',u,v,t',co,read'⟩,hr,
    W,P,A,G,K,M,F',words,layout,hf,ef,cuts,
    actualAllPrefixUpperMaps H hw ha l tw dom cnt hf (fun D J v' => by
      have ev := ((ef D J).mp v').2
      exact ⟨ev.1,fun i f r => (ev.2 i f (typed ev.1 r).1 r).choose_spec.2.1⟩)⟩

theorem rawRep (H : ZF V) {w a L C E Q X B R b : V}
    (ha : ord a) (D : Raw w a L C E Q X B R) (ba : le b a) (pb : ¬ void b) :
    ∃ q, Represents X R b Q q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cuts,all⟩ := D.layout
  obtain ⟨f,g,h⟩ := all b ba
  obtain ⟨p,gp,_,kp,_⟩ := quotientMap H D.tw D.lad ha ba pb
  obtain ⟨q,gq,e⟩ := chain H g gp
  refine ⟨q,gq,?_⟩
  intro x y hx hy
  obtain ⟨u,xu⟩ := total g hx
  obtain ⟨v,yv⟩ := total g hy
  obtain ⟨s,us⟩ := total gp (typed g xu).2
  obtain ⟨t,vt⟩ := total gp (typed g yv).2
  exact (kerEq gq ((e x s).mpr ⟨u,xu,us⟩) ((e y t).mpr ⟨v,yv,vt⟩)).trans
    ((kerEq gp us vt).symm.trans ((kp u v (typed g xu).2 (typed g yv).2).trans
      ((h x y u v xu yv).trans (cuts b x y ba hx hy).symm)))

theorem crossReverse (H : ZF V) {w a L C E Q L' C' E' Q' b c : V}
    (hw : omega w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (lad' : ladder w a L') (tw' : tower w a L' C' E' Q')
    (ba : le b a) (cb : c ∈ b) (rev : emb (row Q b) (row Q c)) :
    emb (row Q' b) (row Q' c) := by
  have bothWays := actualCrossLadderRows H hw ha lad lad' tw tw' cnt
  exact compose H (bothWays b ba).2 (compose H rev (bothWays c (.inl (subOfLe ha ba c cb))).1)

/-- The zero-target obstruction with no interval or raw presentation input. -/
theorem nonzeroTarget (H : ZF V) {w a L C E Q b c : V} (hw : omega w)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ba : le b a) (cb : c ∈ b) (rev : emb (row Q b) (row Q c)) : ¬ void c := by
  intro vc
  obtain ⟨z,zw,vz⟩ := hw.1.1
  have e := emptyEq H vz vc
  subst z
  obtain ⟨o,_,s⟩ := hw.1.2 c zw
  have ob := succLt H (leOrd ha ba) s cb
  have oa : le o a := ob.elim (fun k => .inl (subOfLe ha ba _ k)) (fun k => k.symm ▸ ba)
  have occ : Occupied C a := fun j ja _ => towerOccupied H hw ha lad tw j ja
  exact firstStrict H hw tw lad ha vc s oa
    (compose H (IU4101.rowMono H tw lad ha hw occ ob ba) rev)

/-- A reverse injection on any of the original towers gives a set of
pairs on the actual addressed space. Its sections are entire classes,
and any two choices from them test exactly the original prefix. -/
theorem rawRelation (H : ZF V) {w a L C E Q X B R b c : V}
    (hw : omega w) (ha : ord a) (D : Raw w a L C E Q X B R)
    (ba : le b a) (cb : c ∈ b) (rev : emb (row Q b) (row Q c)) :
    ∃ f S, graph f (el X) (row Q c) ∧ FullRelation X C c S ∧
      (∀ x y, val S x y ↔ ∃ A, val f x A ∧ y ∈ A) ∧
      ∀ x y u v, val S x u → val S y v → (meet R b x y ↔ rel E c u v) := by
  have pc := nonzeroTarget H hw ha D.lad D.tw ba cb rev
  obtain ⟨q,gq,kq⟩ := rawRep H ha D ba (fun z => z c cb)
  obtain ⟨r,gr,ir⟩ := rev
  obtain ⟨f,gf,e⟩ := chain H gq gr
  obtain ⟨S,s,h,k⟩ := assignmentRelation H D.tw (.inl (subOfLe ha ba _ cb)) pc gf D.lad ha
  refine ⟨f,S,gf,s,h,?_⟩
  intro x y u v xu yv
  obtain ⟨A,xA,_⟩ := (h x u).mp xu
  obtain ⟨Z,yZ,_⟩ := (h y v).mp yv
  obtain ⟨i,xi,iA⟩ := (e x A).mp xA
  obtain ⟨j,yj,jZ⟩ := (e y Z).mp yZ
  have test : i = j ↔ A = Z :=
    ⟨fun l => unique gr (l ▸ iA) jZ,fun l => ir i j Z (l ▸ iA) jZ⟩
  exact (kq x y (typed gf xA).1 (typed gf yZ).1).symm.trans ((kerEq gq xi yj).trans
    (test.trans ((kerEq gf xA yZ).symm.trans (k x y u v xu yv))))
end IU4101.Charts
