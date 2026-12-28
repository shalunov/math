import IU1772PreserveCof
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem through (o : OrdinalSet r) (zr : z ∈ r)
    (l : x = y ∨ x ∈ y) (k : y = z ∨ y ∈ z) : x = z ∨ x ∈ z := by
  rcases l with rfl|l
  · exact k
  rcases k with rfl|k
  · exact .inr l
  exact .inr (o.2.1 _ zr _ k _ l)

theorem transfer_cof (W : Space M) (V : Space N) (s : M ⊆ N)
    (rr : r ∈ M) (o : OrdinalSet r) (em : e ∈ M) (co : Cof M r e)
    (rt : Regular N e) (te : t ∈ e) (nt : n ∈ t) :
    Cof N r e := by
  obtain ⟨oe,⟨g,m,p⟩,a⟩ := co
  refine ⟨oe,⟨_,s m,p⟩,?_⟩
  rintro I k ⟨f,fm,q,c⟩
  let R := pairSep (fun i j => ∃ x ∈ r, ∃ y ∈ r, pair i x ∈ f ∧ pair j y ∈ g ∧
    (x = y ∨ x ∈ y)) I e
  have v := (two fm (s m)).cons (s rr)
  have im := V.down (s em) k
  have rm : R ∈ N := relation V im (s em) v _
    (Test.someIn V (parameter v 0).up.up (Test.someIn V (parameter v 0).up.up.up
      ((Test.edge V Slot.new.up.up.up Slot.new.up (parameter v 1).up.up.up.up).and
        ((Test.edge V Slot.new.up.up Slot.new (parameter v 2).up.up.up.up).and
          ((Test.eq Slot.new.up Slot.new).or (Test.mem Slot.new.up Slot.new))))))
  have all (i) (l : i ∈ I) : ∃ j ∈ e, pair i j ∈ R := by
    obtain ⟨x,h,_⟩ := q.2 _ l
    have xr := (pair_mem_prod.mp (q.1 h)).2
    obtain ⟨j,b,y,d,u,w⟩ := p.2 _ xr
    exact ⟨_,b,rel_pair.mpr ⟨l,b,_,xr,_,d,h,u,w⟩⟩
  obtain ⟨u,um,fn,z⟩ := selected_fn V im (high_index V (s em) rt te nt) rm all
  obtain ⟨b,be,w⟩ := bounded_func rt k um fn
  apply a b be
  have bm := W.down em be
  refine ⟨_,inter_mem W m (W.prod bm rr),⟨fun _ h => (mem_inter.mp h).2,?_⟩,?_⟩
  · intro j l
    obtain ⟨y,d,r⟩ := p.1.2 _ (oe.1 _ be _ l)
    exact ⟨_,mem_inter.mpr ⟨d,pair_mem_prod.mpr ⟨l,(pair_mem_prod.mp (p.1.1 d)).2⟩⟩,
      fun _ h => r _ (mem_inter.mp h).1⟩
  intro x xr
  obtain ⟨i,l,t,tr,hf,gx⟩ := c _ xr
  obtain ⟨j,v,_⟩ := fn.2 _ l
  have jb := w _ l _ v
  obtain ⟨_,_,t',_,y,yr,hf',gy,d⟩ := rel_pair.mp (z _ _ v)
  have eq := (q.2 _ l).unique hf' hf
  subst t'
  exact ⟨_,jb,_,yr,mem_inter.mpr ⟨gy,pair_mem_prod.mpr ⟨jb,yr⟩⟩,
    through o yr gx d⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
