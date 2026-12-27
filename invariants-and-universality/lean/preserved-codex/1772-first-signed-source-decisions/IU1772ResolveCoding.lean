import IU1772CoverageProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


/-! Bounded ordinals and operations on the actual internal injections. -/
namespace Fusion
variable (W : Space M)
variable {d h l s : ZFSet.{u}}

theorem ord_cut (hx : OrdinalSet x) (hy : OrdinalSet y) (sub : x ⊆ y)
    (proper : x ≠ y) : x ∈ y := by
  have ne : ∃ z ∈ y, z ∉ x := by
    by_contra! k
    exact proper (ZFSet.ext fun _ => ⟨fun m => sub m,k _⟩)
  obtain ⟨z,⟨hz,out,h⟩,_⟩ := hy.least ne
  have eq : x = z := by
    apply ZFSet.ext
    intro i
    refine ⟨fun m => ?_,fun m => not_not.mp (h i m)⟩
    rcases hy.2.2 i (sub m) z hz with k|k|k
    · exact k
    · exact (out (k ▸ m)).elim
    exact (out (hx.1 _ m _ k)).elim
  rwa [eq]

theorem comparable (hx : OrdinalSet x) (hy : OrdinalSet y) : x ⊆ y ∨ y ⊆ x := by
  by_cases n : ∃ z ∈ x, z ∉ y
  · obtain ⟨z,⟨hz,out,h⟩,_⟩ := hx.least n
    have sub : z ⊆ y := fun i m => not_not.mp (h i m)
    have eq : z = y := by
      by_contra l
      exact out (ord_cut (hx.sub hz) hy sub l)
    exact .inr fun i m => hx.1 z hz i (eq.symm ▸ m)
  exact .inl fun i hi => by_contra fun k => n ⟨i,hi,k⟩

include W
theorem identity_below (ha : a ∈ M) (sub : a ⊆ b) : Below M a b := by
  let f := pairSep (fun x y => x = y) a a
  have fm : f ∈ M := relation W ha ha (two ha ha) _ (Test.eq Slot.new.up Slot.new)
  refine ⟨_,fm,⟨?_,fun i hi => ⟨i,rel_pair.mpr ⟨hi,hi,rfl⟩,
    fun _ e => (rel_pair.mp e).2.2.symm⟩⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,sub hy⟩
  intro x y z p q
  exact (rel_pair.mp p).2.2.trans (rel_pair.mp q).2.2.symm

theorem restrict_below (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (sub : a ⊆ b) (h : Below M b c) : Below M a c :=
  compose_injections W ha hb hc (identity_below W ha sub) h

theorem times (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (h : Below M a b) (k : Below M c d) : Below M (prod a c) (prod b d) := by
  obtain ⟨f,fm,F⟩ := h
  obtain ⟨g,gm,G⟩ := k
  let R := pairSep (fun x y => ComparePairs M x y fun i j u v =>
    pair i u ∈ f ∧ pair j v ∈ g) (prod a c) (prod b d)
  have v := two fm gm
  have rm : R ∈ M := relation W (W.prod ha hc) (W.prod hb hd) v _
    (cmpTest W Slot.new.up Slot.new (fun _ i j u v => pair i u ∈ f ∧ pair j v ∈ g)
      ((Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up.up.up).and
        (Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up.up.up.up)))
  have read {i j u v} (hi : i ∈ a) (hj : j ∈ c) (hu : u ∈ b) (hv : v ∈ d) :
      pair (pair i j) (pair u v) ∈ R ↔ pair i u ∈ f ∧ pair j v ∈ g :=
    rel_pair.trans ((and_iff_right (pair_mem_prod.mpr ⟨hi,hj⟩)).trans
      ((and_iff_right (pair_mem_prod.mpr ⟨hu,hv⟩)).trans
        (cmp_iff (W.down ha hi) (W.down hc hj) (W.down hb hu) (W.down hd hv))))
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp hp
    obtain ⟨u,fiu,uq⟩ := F.1.2 _ hi
    obtain ⟨v,gjv,vq⟩ := G.1.2 _ hj
    refine ⟨_,(read hi hj (pair_mem_prod.mp (F.1.1 fiu)).2 (pair_mem_prod.mp (G.1.1 gjv)).2).mpr
      ⟨fiu,gjv⟩,?_⟩
    intro z ez
    obtain ⟨s,hs,l,hl,rfl⟩ := mem_prod.mp (rel_pair.mp ez).2.1
    obtain ⟨a1,a2⟩ := (read hi hj hs hl).mp ez
    exact congrArg₂ pair (uq _ a1) (vq _ a2)
  intro x y z l r
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp (rel_pair.mp l).1
  obtain ⟨i',hi',j',hj',rfl⟩ := mem_prod.mp (rel_pair.mp r).1
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp (rel_pair.mp l).2.1
  obtain ⟨a1,a2⟩ := (read hi hj hu hv).mp l
  obtain ⟨b1,b2⟩ := (read hi' hj' hu hv).mp r
  exact congrArg₂ pair (F.2 _ _ _ a1 b1) (G.2 _ _ _ a2 b2)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
