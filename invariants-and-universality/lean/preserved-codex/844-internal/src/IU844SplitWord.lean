import IU844Recover
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b W N j t s z Y Z P A : M}
set_option maxHeartbeats 23000000
set_option maxRecDepth 6900

def Fill (N j t s z : M) : Prop :=
  PrefixEq t z j ∧ ∀ i, i ∈ᵐ N → ¬ i ∈ᵐ j → ∀ a, App s i a ↔ App z i a

theorem ZF.fill (zf : ZF M) (ms : Maps s N b) (mt : Maps t w b)
    (jw : Sub j w) (jN : Sub j N) : ∃ z, Maps z N b ∧ Fill N j t s z := by
  let R := fun i a => (i ∈ᵐ j ∧ App t i a) ∨ (¬ i ∈ᵐ j ∧ App s i a)
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have tt : ∀ i, i ∈ᵐ N → ∃! a, R i a := by
    intro i hi
    by_cases h : i ∈ᵐ j
    · obtain ⟨a,ia⟩ := mt.1.total (jw _ h)
      exact ⟨a,.inl ⟨h,ia⟩,fun _ hy => mt.1.unique (hy.resolve_right (fun p => p.1 h)).2 ia⟩
    · obtain ⟨a,ia⟩ := ms.1.total hi
      exact ⟨a,.inr ⟨h,ia⟩,fun _ hy => ms.1.unique (hy.resolve_left (fun p => h p.1)).2 ia⟩
  obtain ⟨z,gz,rep⟩ := zf.graphOf _ N dr tt
  refine ⟨z,⟨gz,?_⟩,?_,?_⟩
  · intro i a iN ia
    rcases ((rep i a).1 ia).2 with ⟨ij,ta⟩|⟨_,sa⟩
    · exact mt.2 i a (jw i ij) ta
    · exact ms.2 i a iN sa
  · intro i ij a
    exact ⟨fun ta => (rep i a).2 ⟨jN i ij,.inl ⟨ij,ta⟩⟩,
      fun p => (((rep i a).1 p).2.resolve_right (fun h => h.1 ij)).2⟩
  · intro i iN ij a
    exact ⟨fun sa => (rep i a).2 ⟨iN,.inr ⟨ij,sa⟩⟩,
      fun p => (((rep i a).1 p).2.resolve_left (fun h => ij h.1)).2⟩

theorem ZF.splitWord (zf : ZF M) (mt : Maps t w b) (jw : Sub j w) (jN : Sub j N)
    (fw : FuncSpace N b W) (fy : FuncSpace j b Y)
    (hz : ∀ z, z ∈ᵐ Z ↔ z ∈ᵐ W ∧ PrefixEq t z j)
    (prod : Product Z Y P) : Injection W P := by
  let R := fun s p => ∃ z x, z ∈ᵐ W ∧ x ∈ᵐ Y ∧ Fill N j t s z ∧ PrefixEq s x j ∧ Ordered z x p
  have dr : Internal₂ R := by
    intro α u v hu hv
    unfold R Fill
    repeat' first | apply FO.pref | in_step
  have tt : ∀ s, s ∈ᵐ W → ∃! p, R s p := by
    intro s sw
    have ms := (fw s).1 sw
    obtain ⟨z,mz,h⟩ := zf.fill ms mt jw jN
    obtain ⟨x,mx,eq⟩ := zf.initial ms jN
    obtain ⟨p,op⟩ := zf.ordered z x
    refine ⟨p,⟨z,x,(fw z).2 mz,(fy x).2 mx,h,eq.symm,op⟩,?_⟩
    rintro q ⟨a,d,aw,dy,f,sd,oq⟩
    have za : z = a := by
      refine zf.graph_ext mz.1 ((fw a).1 aw).1 ?_
      intro i iN v
      by_cases ij : i ∈ᵐ j
      · exact (h.1 i ij v).symm.trans (f.1 i ij v)
      · exact (h.2 i iN ij v).symm.trans (f.2 i iN ij v)
    obtain rfl := za
    obtain rfl := zf.graph_ext mx.1 ((fy d).1 dy).1 (eq.trans sd)
    exact zf.ordered_unique oq op
  obtain ⟨f,gf,rep⟩ := zf.graphOf _ W dr tt
  refine ⟨f,⟨gf,?_⟩,?_⟩
  · intro s p _ sp
    obtain ⟨_,z,x,zw,xy,h,_,o⟩ := (rep s p).1 sp
    exact (prod p).2 ⟨z,x,(hz z).2 ⟨zw,h.1⟩,xy,o⟩
  · intro s u p sp up
    obtain ⟨sw,z,x,_,_,h,sx,o⟩ := (rep s p).1 sp
    obtain ⟨uw,z',x',_,_,h',ux,o'⟩ := (rep u p).1 up
    obtain ⟨rfl,rfl⟩ := o.inj o'
    refine zf.graph_ext ((fw s).1 sw).1 ((fw u).1 uw).1 ?_
    intro i iN v
    by_cases ij : i ∈ᵐ j
    · exact (sx i ij v).trans (ux i ij v).symm
    · exact (h.2 i iN ij v).trans (h'.2 i iN ij v).symm

theorem ZF.byWords (zf : ZF M) (hw : Omega w) (cb : FuncSpace w b c)
    (nw : N ∈ᵐ w) (fw : FuncSpace N b W) (jN : Sub j N)
    (hz : ∀ z, z ∈ᵐ Z ↔ z ∈ᵐ W ∧ PrefixEq t z j)
    (ca : Cylinder c t j A) : ByWords c N Z A := by
  intro r
  rw [ca r]
  refine and_congr_right (fun rc => ⟨?_,?_⟩)
  · intro tr
    obtain ⟨s,ms,sr⟩ := zf.initial ((cb r).1 rc) (zf.natSub hw nw)
    exact ⟨s,(hz s).2 ⟨(fw s).2 ms,tr.trans (sr.shorten jN).symm⟩,sr⟩
  · rintro ⟨z,zz,zr⟩
    exact ((hz z).1 zz).2.trans (zr.shorten jN)

end IU844
