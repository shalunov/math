import IU841Ordered
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass agrees cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}

structure Paired (z : d.ZF) (P p t : M) : Prop where
  space : spec P (fun x => sub x d.w)
  left : fn (el P) (el P) p
  right : fn (el P) (el P) t
  evenBit : projects z p (fun i => i+i)
  oddBit : projects z t (fun i => (i+i).next)

theorem paired (h : d.Inputs K) (c : Chart d P f g) {a b : M} (eo : d.evenOdd a b) :
    ∃ p t, Paired h.zf P p t ∧
      (∀ x y s u, ap a x y → ap f x s → ap f y u → ap p s u) ∧
      (∀ x y s u, ap b x y → ap f x s → ap f y u → ap t s u) := by
  obtain ⟨_,l⟩ := coordinateIndex h.zf eo a (.inl rfl)
  obtain ⟨_,r⟩ := coordinateIndex h.zf eo b (.inr rfl)
  obtain ⟨p,fp,_,mp⟩ := onSubsets h c l
  obtain ⟨t,ft,_,mt⟩ := onSubsets h c r
  have both (s u v : M) (su : ap p s u) (sv : ap t s v) (i : NatI h.zf) :
      (E i.val u ↔ E (i+i).val s) ∧ (E i.val v ↔ E (i+i).next.val s) := by
    obtain ⟨x,⟨xc,sx⟩,_⟩ := c.toGraph.2 s (apTyped fp.1 su).1
    obtain ⟨y,⟨yc,xy⟩,_⟩ := eo.1.2 x xc
    obtain ⟨z,⟨zc,xz⟩,_⟩ := eo.2.1.2 x xc
    obtain ⟨u',⟨_,yu⟩,_⟩ := c.toSubset.2 y yc
    obtain ⟨v',⟨_,zv⟩,_⟩ := c.toSubset.2 z zc
    have xs := (c.forward _ _).mpr ((c.reverse _ _).mp sx)
    obtain rfl := apUnique fp (mp _ _ _ _ xy xs yu) su
    obtain rfl := apUnique ft (mt _ _ _ _ xz xs zv) sv
    have e := eo.2.2 _ _ _ xy xz _ _ _ (addVal h.zf i i) (i+i).step d.o
    exact ⟨(((c.forward _ _).mp yu).2.2 _ i.nat).symm.trans
      (e.1.trans (((c.forward _ _).mp xs).2.2 _ (i+i).nat)),
      (((c.forward _ _).mp zv).2.2 _ i.nat).symm.trans
      (e.2.trans (((c.forward _ _).mp xs).2.2 _ (i+i).next.nat))⟩
  refine ⟨p,t,⟨c.space,fp,ft,?_,?_⟩,mp,mt⟩
  · intro s u su i
    obtain ⟨v,⟨_,sv⟩,_⟩ := ft.2 s (apTyped fp.1 su).1
    exact (both s u v su sv i).1
  · intro s v sv i
    obtain ⟨u,⟨_,su⟩,_⟩ := fp.2 s (apTyped ft.1 sv).1
    exact (both s u v su sv i).2

theorem subsetExt (z : d.ZF) (space : spec P (fun x => sub x d.w))
    (xp : E x P) (yp : E y P) (eq : ∀ i : NatI z, E i.val x ↔ E i.val y) : x = y :=
  z.ext _ _ fun i => ⟨fun ix => (eq ⟨i,(space x).mp xp i ix⟩).mp ix,
    fun iy => (eq ⟨i,(space y).mp yp i iy⟩).mpr iy⟩

theorem oddInjective {z : d.ZF} : Function.Injective (fun i : NatI z => (i+i).next) := by
  intro i j eq
  have e : i+i = j+j := add_right_cancel (b := 1) (by rw [NN.addOne,NN.addOne]; exact eq)
  exact le_antisymm (le_of_not_gt fun t => (add_lt_add t t).ne e.symm)
    (le_of_not_gt fun t => (add_lt_add t t).ne e)

theorem Paired.glue {z : d.ZF} (c : Paired z P p t) (xp : E x P) (yp : E y P) :
    ∃ w, E w P ∧ ap p w x ∧ ap t w y := by
  have : Nonempty M := ⟨d.z⟩
  let F (j : M) := ∃ i l, IU842.nsum d.z d.w i i l ∧
    ((j = l ∧ IU842.e i x) ∨ (IU842.succ l j ∧ IU842.e i y))
  obtain ⟨w,ew⟩ := (zf842 z).sep d.w F (by fm)
  have wp := (c.space _).mpr (fun i iw => ((ew i).mp iw).1)
  obtain ⟨a,⟨ap',wa⟩,_⟩ := c.left.2 w wp
  obtain ⟨b,⟨bp,wb⟩,_⟩ := c.right.2 w wp
  have unpack (j : M) (hj : F j) :
      ∃ i : NatI z, (j = (i+i).val ∧ E i.val x) ∨ (j = (i+i).next.val ∧ E i.val y) := by
    obtain ⟨k,l,s,r⟩ := hj
    let i : NatI z := ⟨k,r.elim (fun a => (c.space _).mp xp k a.2) (fun a => (c.space _).mp yp k a.2)⟩
    rw [(zf842 z).sumUnique s (NN.add i i)] at r
    exact ⟨i,r.imp id (fun e => ⟨z.unique e.1 (i+i).step,e.2⟩)⟩
  refine ⟨w,wp,?_,?_⟩
  · suffices a = x by exact this ▸ wa
    apply subsetExt z c.space ap' xp
    intro i
    rw [c.evenBit _ _ wa i]
    refine ⟨fun e => ?_,fun ix => (ew _).mpr ⟨(i+i).nat,_,_,NN.add i i,.inl ⟨rfl,ix⟩⟩⟩
    obtain ⟨j,⟨e',jx⟩|⟨e',_⟩⟩ := unpack _ ((ew _).mp e).2
    · have ij : i = j := oddInjective (congrArg NN.next (NN.ext e'))
      exact ij.symm ▸ jx
    · exact (noAdjacent z (addVal z j j) (addVal z i i) (e'.symm ▸ (j+j).step)).elim
  · suffices b = y by exact this ▸ wb
    apply subsetExt z c.space bp yp
    intro i
    rw [c.oddBit _ _ wb i]
    refine ⟨fun e => ?_,fun iy => (ew _).mpr ⟨(i+i).next.nat,_,_,NN.add i i,.inr ⟨(i+i).step,iy⟩⟩⟩
    obtain ⟨j,⟨e',_⟩|⟨e',jy⟩⟩ := unpack _ ((ew _).mp e).2
    · exact (noAdjacent z (addVal z i i) (addVal z j j) (e' ▸ (i+i).step)).elim
    · have ij : i = j := oddInjective (NN.ext e')
      exact ij.symm ▸ jy
end
end IU841.Link
