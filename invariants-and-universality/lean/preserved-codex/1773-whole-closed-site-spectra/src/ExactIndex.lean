import ExactListing

/-! The actual ordinal parameter in the ground is the order type of
the infinite initials below L. Its cardinal is computed in that ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion


theorem compress (W : Space M) (ha : a ∈ M) (hb : b ∈ M) (ob : OrdinalSet b)
    (le : Below M a b) (least : ∀ z ∈ b, ¬ Below M a z) : EqualSize M a b := by
  obtain ⟨F,hF,inj⟩ := le
  have v := two ha hF
  obtain ⟨X,hX,h⟩ := select W hb v
    (Test.someIn W (parameter v 0) (Test.edge W Slot.new input.up (parameter v 1).up))
  obtain ⟨c,hc,sub,o,G,hm,e⟩ := listing W hb ob hX (fun _ hz => ((h _).mp hz).1)
  let H := pairSep (fun z t => ∃ y ∈ b, pair z y ∈ F ∧ pair t y ∈ G) a c
  have p := (two hF hm).cons hb
  have m : H ∈ M := relation W ha hc p _ (Test.someIn W (parameter p 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter p 1).up.up.up).and
      (Test.edge W Slot.new.up Slot.new (parameter p 2).up.up.up)))
  have eq (z t) : pair z t ∈ H ↔ z ∈ a ∧ t ∈ c ∧ ∃ y ∈ b, pair z y ∈ F ∧ pair t y ∈ G :=
    rel_pair
  have inH : Injects a c H := by
    refine ⟨⟨rel_sub,?_⟩,?_⟩
    · intro z za
      obtain ⟨y,zy,uniq⟩ := inj.1.2 _ za
      have yb := (pair_mem_prod.mp (inj.1.1 zy)).2
      obtain ⟨t,tc,ty⟩ := (e.range y).mp ((h y).mpr ⟨yb,z,za,zy⟩)
      refine ⟨t,(eq _ _).mpr ⟨za,tc,y,yb,zy,ty⟩,?_⟩
      intro u zu
      obtain ⟨_,_,w,_,zw,uw⟩ := (eq _ _).mp zu
      exact e.inject.2 _ _ _ (uniq _ zw ▸ uw) ty
    · intro i j t it jt
      obtain ⟨_,tc,y,_,iy,ty⟩ := (eq _ _).mp it
      obtain ⟨_,_,z,_,jz,tz⟩ := (eq _ _).mp jt
      exact inj.2 _ _ _ iy ((e.inject.1.2 _ tc).unique tz ty ▸ jz)
  have onto : ∀ t ∈ c, ∃ z ∈ a, pair z t ∈ H := by
    intro t tc
    obtain ⟨y,ty,_⟩ := e.inject.1.2 _ tc
    obtain ⟨yb,z,za,zy⟩ := (h _).mp ((e.range _).mpr ⟨t,tc,ty⟩)
    exact ⟨z,za,(eq _ _).mpr ⟨za,tc,y,yb,zy,ty⟩⟩
  have equal : c = b := by
    by_contra ne
    exact least c (ord_cut o ob sub ne) ⟨H,m,inH⟩
  exact equal ▸ (show EqualSize M a c from ⟨H,m,inH,onto⟩)

theorem cardinal_inside (W : Space M) (hl : L ∈ M) (o : OrdinalSet L) (al : a ∈ L) :
    ∃ b ∈ L, Initial M b ∧ EqualSize M a b := by
  have ha := W.down hl al
  obtain ⟨b,⟨bl,le,least⟩,_⟩ := o.least (d := Below M a)
    ⟨a,al,identity_below W ha (fun _ h => h)⟩
  have bm := W.down hl bl
  refine ⟨b,bl,⟨o.sub bl,?_⟩,compress W ha bm (o.sub bl) le least⟩
  intro t tb k
  exact least t tb (compose_injections W ha bm (W.down bm tb) le k)

/-- Ground parameters before the greater-than-index choice of the first site. -/
def IndexData (M L a b : ZFSet.{u}) :=
  a ∈ L ∧ b ∈ L ∧ OrdinalSet a ∧ Initial M b ∧ EqualSize M a b ∧
  ∃ F ∈ M, Injects a L F ∧
    (∀ t ∈ L, Relative.Infinite M t ↔ ∃ i ∈ a, pair i t ∈ F) ∧
    (∀ i ∈ a, ∀ j ∈ a, ∀ s ∈ L, ∀ t ∈ L, pair i s ∈ F → pair j t ∈ F → (i ∈ j ↔ s ∈ t))

theorem index_data (W : Space M) (hl : L ∈ M) (o : OrdinalSet L) (nf : ¬ Fixed M L) :
    ∃ a b, IndexData M L a b := by
  obtain ⟨X,m,h⟩ := select W hl (two hl hl) (Test.Infinite W input)
  obtain ⟨a,_,incl,oa,F,fm,e⟩ := listing W hl o m (fun _ k => ((h _).mp k).1)
  have hit : ∀ t ∈ L, Relative.Infinite M t ↔ ∃ i ∈ a, pair i t ∈ F :=
    fun t ht => (and_iff_right ht).symm.trans ((h t).symm.trans (e.range t))
  have ne : a ≠ L := by
    rintro rfl
    exact nf ⟨F,fm,e.inject,hit,e.strict⟩
  have al := ord_cut oa o incl ne
  obtain ⟨b,bl,init,size⟩ := cardinal_inside W hl o al
  exact ⟨a,b,al,bl,oa,init,size,F,fm,e.inject,hit,e.strict⟩

theorem IndexData.bound (h : IndexData M L a b) (W : Space M) (hl : L ∈ M)
    (large : ∃ v ∈ L, pair (ord 0) v ∈ V ∧ b ∈ v) : AlephBound M L V a := by
  obtain ⟨al,_,oa,init,size,e⟩ := h
  obtain ⟨v,vl,zero,wide⟩ := large
  exact ⟨W.down hl al,oa,e,v,vl,zero,b,wide,init,size⟩

end ClosedSites.Shared
end
