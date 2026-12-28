import SiteRow
import IU1772Criteria

/-! The printed bound on the aleph index inside a membership structure.
The order enumeration and its cardinal comparison are model sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}

variable {a b X Y F W : ZFSet.{u}}

/-- A model enumeration of all infinite initials strictly below L in order,
and a witness of the cardinal bound on its domain at the zeroth site. -/
structure AlephBound (N L V a : ZFSet.{u}) : Prop where
  index : a ∈ N
  ordinal : OrdinalSet a
  enumerate : ∃ W ∈ N, Injects a L W ∧
    (∀ t ∈ L, Relative.Infinite N t ↔ ∃ i ∈ a, pair i t ∈ W) ∧
    (∀ i ∈ a, ∀ j ∈ a, ∀ s ∈ L, ∀ t ∈ L, pair i s ∈ W → pair j t ∈ W → (i ∈ j ↔ s ∈ t))
  short : ∃ v ∈ L, pair (ord 0) v ∈ V ∧ ∃ b ∈ v, Initial N b ∧ EqualSize N a b

theorem transfer_bound (U : Space M) (pres : Preserves M N) (inc : M ⊆ N)
    (hl : L ∈ M) (h : AlephBound M L V a) : AlephBound N L V a := by
  refine ⟨inc h.index,h.ordinal,?_,?_⟩
  · obtain ⟨w,hw,inj,hit,mono⟩ := h.enumerate
    refine ⟨w,inc hw,inj,fun t ht => ?_,mono⟩
    rw [← hit t ht,Relative.Infinite,Relative.Infinite,pres.1 _ (U.down hl ht)]
  · obtain ⟨v,hv,e,c,hc,i,f,hf,g⟩ := h.short
    exact ⟨v,hv,e,c,hc,(pres.1 c (U.down (U.down hl hv) hc)).mp i,f,inc hf,g⟩

/-- Pull an injection back through an enumeration on the part of its
range in question. The comparison function itself belongs to N. -/
theorem index_comparison (U : Space N) (hr : r ∈ N) (ha : a ∈ N)
    (hf : F ∈ N) (hw : W ∈ N) (f : Injects r r F) (w : Injects a L W)
    (covered : ∀ i ∈ r, ∀ t, pair i t ∈ F → ∃ z ∈ a, pair z t ∈ W) :
    Below N r a := by
  have v := ((two hr ha).cons hf).cons hw
  have x := parameter v 2
  have y := parameter v 3
  obtain ⟨K,hK,h⟩ := select U (U.prod hr ha) v
    (Test.someIn U x (Test.someIn U y.up
      ((Test.pairIs U Slot.new.up Slot.new input.up.up).and
        (Test.someIn U x.up.up ((Test.edge U Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
          (Test.edge U Slot.new.up Slot.new (parameter v 0).up.up.up))))))
  have eq (i z) : pair i z ∈ K ↔ i ∈ r ∧ z ∈ a ∧ ∃ t ∈ r, pair i t ∈ F ∧ pair z t ∈ W := by
    rw [h,pair_mem_prod]
    constructor
    · rintro ⟨⟨hi,hz⟩,i',_,z',_,e,rest⟩
      change pair i z = pair i' z' at e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨hi,hz,rest⟩
    · rintro ⟨hi,hz,rest⟩
      exact ⟨⟨hi,hz⟩,i,hi,z,hz,rfl,rest⟩
  refine ⟨K,hK,⟨fun z hz => ((h z).mp hz).1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨t,it,uniq⟩ := f.1.2 i hi
    obtain ⟨z,hz,zt⟩ := covered i hi t it
    refine ⟨z,(eq _ _).mpr ⟨hi,hz,t,(pair_mem_prod.mp (f.1.1 it)).2,it,zt⟩,?_⟩
    intro z' k
    obtain ⟨_,_,t',_,h',e⟩ := (eq _ _).mp k
    obtain rfl := uniq t' h'
    exact w.2 _ _ _ e zt
  · intro i j z iz jz
    obtain ⟨_,hz,t,_,it,zt⟩ := (eq _ _).mp iz
    obtain ⟨_,_,s,_,js,zs⟩ := (eq _ _).mp jz
    obtain rfl := (w.1.2 z hz).unique zt zs
    exact f.2 _ _ _ it js

theorem reduce_size (U : Space N) (hr : r ∈ N) (ha : a ∈ N) (hb : b ∈ N)
    (h : Below N r a) (g : EqualSize N a b) : Below N r b := by
  obtain ⟨f,hf,fi⟩ := h
  obtain ⟨w,hw,wi,_⟩ := g
  have v := (((two hr hb).cons ha).cons hf).cons hw
  obtain ⟨K,hK,hK'⟩ := select U (U.prod hr hb) v
    (Test.someIn U (parameter v 3) (Test.someIn U (parameter v 4).up
      ((Test.pairIs U Slot.new.up Slot.new input.up.up).and
        (Test.someIn U (parameter v 2).up.up
          ((Test.edge U Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
          (Test.edge U Slot.new Slot.new.up (parameter v 0).up.up.up))))))
  have eq (i z) : pair i z ∈ K ↔ i ∈ r ∧ z ∈ b ∧ ∃ t ∈ a, pair i t ∈ f ∧ pair t z ∈ w := by
    rw [hK',pair_mem_prod]
    constructor
    · rintro ⟨⟨hi,hz⟩,i',_,z',_,e,rest⟩
      change pair i z = pair i' z' at e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨hi,hz,rest⟩
    · rintro ⟨hi,hz,rest⟩
      exact ⟨⟨hi,hz⟩,i,hi,z,hz,rfl,rest⟩
  refine ⟨K,hK,⟨fun z hz => ((hK' z).mp hz).1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨t,it,uniq⟩ := fi.1.2 i hi
    have ht := (pair_mem_prod.mp (fi.1.1 it)).2
    obtain ⟨z,tz,unique⟩ := wi.1.2 t ht
    refine ⟨z,(eq i z).mpr ⟨hi,(pair_mem_prod.mp (wi.1.1 tz)).2,t,ht,it,tz⟩,?_⟩
    intro z' e
    obtain ⟨_,_,u,_,iu,uz⟩ := (eq _ _).mp e
    obtain rfl := uniq u iu
    exact unique z' uz
  · intro i j z iz jz
    obtain ⟨_,_,t,_,it,tz⟩ := (eq _ _).mp iz
    obtain ⟨_,_,s,_,js,sz⟩ := (eq _ _).mp jz
    obtain rfl := wi.2 _ _ _ tz sz
    exact fi.2 _ _ _ it js

theorem nonfixed (U : Space N) (hl : L ∈ N) (hr : r ∈ N) (init : Initial N r)
    (sub : r ⊆ L) (short : AlephBound N L V a)
    (first : ∀ v ∈ L, pair (ord 0) v ∈ V → v ∈ r) : ¬ Fixed N r := by
  rintro ⟨f,hf,fi,hit,_⟩
  obtain ⟨w,hw,wi,enum,_⟩ := short.enumerate
  obtain ⟨v,hv,zero,b,hb,_,eq⟩ := short.short
  have br := init.1.1 _ (first v hv zero) _ hb
  apply init.2 _ br
  apply reduce_size U hr short.index (U.down (U.down hl hv) hb) _ eq
  apply index_comparison U hr short.index hf hw fi wi
  intro i hi t e
  have ht := (pair_mem_prod.mp (fi.1.1 e)).2
  exact (enum _ (sub ht)).mp ((hit t ht).mpr ⟨i,hi,e⟩)

theorem Row.not_fixed (H : Row N δ L V) (short : AlephBound N L V a)
    (i : Iic δ) (lim : IsSuccLimit i.val) : ¬ Fixed N (initialUnion L V i.val) := by
  refine nonfixed H.space H.target (H.cut_mem i.property)
    (H.cut_initial i.property lim) (fun _ h => (ZFSet.mem_sep.mp h).1) short ?_
  intro v _ e
  obtain ⟨j,eq⟩ := coordinate (lim.pos.trans_le i.property)
  rw [← eq] at e
  rw [H.identify e]
  exact H.site_below i.property lim (eq.trans_lt lim.pos)

end ClosedSites.Model
end
