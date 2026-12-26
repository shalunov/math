import IU844Empirical
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


def WordCell (W t k Z : M) : Prop :=
  ∀ x, x ∈ᵐ Z ↔ x ∈ᵐ W ∧ PrefixEq t x k

theorem ZF.cell (zf : ZF M) (W t k : M) : ∃ Z, WordCell W t k Z :=
  zf.sep (fun x => PrefixEq t x k) W (by repeat' first | apply FO.pref | in_step)

theorem WordCell.merge (hz : WordCell W t k.val Z) (kN : k ≤ N)
    (fw : FuncSpace N.val b W) (fy : FuncSpace k.val b Y)
    (prod : Product Z Y Q) : Injection Q W := by
  let Rel := fun z x f => Maps f N.val b ∧ Fill N.val k.val x z f
  have dr : Internal₃ Rel := by
    intro α z x f hz' hx hf
    unfold Rel Fill
    repeat' first | apply FO.maps | apply FO.pref | in_step
  have tot : ∀ z x, z ∈ᵐ Z → x ∈ᵐ Y → ∃! f, Rel z x f := by
    intro z x zz xy
    obtain ⟨f,mf,pf⟩ := A.zf.fill ((fw z).1 ((hz z).1 zz).1) ((fy x).1 xy) (Sub.refl _) kN
    refine ⟨f,⟨mf,pf⟩,?_⟩
    rintro g ⟨mg,pg⟩
    refine A.zf.graph_ext mg.1 mf.1 ?_
    intro a an c
    by_cases ak : a ∈ᵐ k.val
    · exact (pg.1 a ak c).symm.trans (pf.1 a ak c)
    · exact (pg.2 a an ak c).symm.trans (pf.2 a an ak c)
  obtain ⟨g,gg,rep⟩ := A.zf.pairMap dr prod tot
  refine ⟨g,⟨gg,?_⟩,?_⟩
  · intro x f _ p
    obtain ⟨_,_,_,_,_,mf,_⟩ := (rep x f).1 p
    exact (fw f).2 mf
  · intro a a' f af a'f
    obtain ⟨z,x,zz,xy,o,_,pf⟩ := (rep a f).1 af
    obtain ⟨z',x',zz',xy',o',_,pf'⟩ := (rep a' f).1 a'f
    obtain rfl := A.zf.graph_ext ((fy x).1 xy).1 ((fy x').1 xy').1 (pf.1.trans pf'.1.symm)
    obtain ⟨zw,tz⟩ := (hz z).1 zz
    obtain ⟨zw',tz'⟩ := (hz z').1 zz'
    have eq : z = z' := by
      refine A.zf.graph_ext ((fw z).1 zw).1 ((fw z').1 zw').1 ?_
      intro a an c
      by_cases ak : a ∈ᵐ k.val
      · exact (tz.symm.trans tz') a ak c
      · exact (pf.2 a an ak c).trans (pf'.2 a an ak c).symm
    obtain rfl := eq
    exact A.zf.ordered_unique o o'

theorem WordCell.size (hz : WordCell W t k.val Z) (kN : k ≤ N) (tw : t ∈ᵐ W)
    (tb : Two b) (fw : FuncSpace N.val b W) :
    ∃ B : Num A, Size Z B ∧ 0 < B ∧ B*pow2 k = pow2 N := by
  obtain ⟨Y,fy⟩ := A.zf.mapsSpace k.val b
  obtain ⟨Q,hQ⟩ := A.zf.product Z Y
  have sw := Size.words N tb fw
  obtain ⟨B,sb⟩ := sw.subset (Y := Z) (fun x h => ((hz x).1 h).1)
  have sq := sb.product (Size.words k tb fy) hQ
  refine ⟨B,sb,sb.nonempty.2 ⟨t,(hz t).2 ⟨tw,PrefixEq.refl _ _⟩⟩,le_antisymm ?_ ?_⟩
  · exact sq.le sw (hz.merge kN fw fy hQ)
  · exact sw.le sq (A.zf.splitWord ((fw t).1 tw) kN kN fw fy hz hQ)

def Solid (W k T : M) : Prop :=
  ∀ x y, x ∈ᵐ T → y ∈ᵐ W → PrefixEq x y k → y ∈ᵐ T

theorem FO.solid (W : M) : Internal₂ (Solid W) := by
  intro α i x hi hx
  unfold Solid
  repeat' first | apply FO.pref | in_step

theorem WordCell.solid {e : M} (hz : WordCell W t e Z) : Solid W e Z :=
  fun x y xz yw xy => (hz y).2 ⟨yw,((hz x).1 xz).2.trans xy⟩

theorem Solid.diff {e : M} (st : Solid W e T) (sz : Solid W e Z)
    (tw : Sub T W) (d : Diff T Z V) : Solid W e V := by
  intro x y xv yw xy
  obtain ⟨xt,nz⟩ := (d x).1 xv
  exact (d y).2 ⟨st _ _ xt yw xy,fun yz => nz (sz _ _ yz (tw _ xt) xy.symm)⟩

end IU844
