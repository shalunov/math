import IU611RootLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem rootCoverage (a0 : DoubleCode M c r k u v w) (mq : GraphOn M q c)
    (mp : GraphOn M p c) (eq : Kernel M c q r) (ep : Kernel M c p k)
    (hx : M.mem x c) :
    Large M (fun i => ∃ j, RootLabel M p q u v w (M.app q x) (M.app p x) i j) := by
  apply (Martin.present a0.hc hx w).mp
  intro o h
  obtain ⟨t,ht⟩ := tcExists (M.pair w (IU823FO.degree o))
  have s : Seed M w (IU823FO.degree o) t := ht
  let N := model ht.2.1
  let J := inc ht.2.1
  haveI : ZF N := modelZF _
  let X : N.obj := ⟨x,h t ht⟩
  obtain ⟨_,_,_,_,_,code⟩ := a0.root
  obtain ⟨_,_,_,_,_,key⟩ := a0.point
  obtain ⟨hu,hv⟩ := tagsInside ht.2.1 s.param a0.tag code.1.1 key.1.1
  obtain ⟨C,R,g⟩ := localGraph a0.hc code ht.2.1 hu
  obtain ⟨C',K,g'⟩ := localGraph a0.hc key ht.2.1 hv
  obtain rfl := ZF.ext (M:=N) C C' (fun i => (g.1 i).trans (g'.1 i).symm)
  have mx : N.mem X C := (g.2.2.1 X).mpr hx
  obtain ⟨Z,xz,sub,same,fib⟩ := fibreInModel mq eq g mx
  obtain ⟨B,ob,bc,xb,hom⟩ := a0.cell s hu hv g g' mx xz sub same
  let L := N.ordered ⟨u,hu⟩ ⟨v,hv⟩
  let U := N.ordered L Z
  obtain ⟨i,hi,v⟩ := ordinalDecoding.mp ob
  have oi := (innerOrdinalIff ht.2.1 i).mpr hi
  refine ⟨_,oi,t,J.up Z,J.up L,J.up U,J.up B,_,ht,?_,J.ordered,J.ordered,U.2,
    (localAtIff ht.2.1 U i B).mpr v,J.mem.mpr xb,?_⟩
  · intro z
    rw [fib]
    exact and_congr ⟨fun ⟨Y,e⟩ => e ▸ Y.2,fun m => ⟨⟨z,m⟩,rfl⟩⟩ Iff.rfl
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hz
  have my := (g.2.2.1 y).mp (bc _ hy)
  have e := (ep.2 _ _ hx my).mp ((g'.2.2.2 _ _ mx (bc _ hy)).mp (hom _ hy))
  rw [e]
  exact mp.2 _ my

end IU611.Fusion
