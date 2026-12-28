import IU1772GapsMinimal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem cofinal_regular (W : Space N) (rm : r ∈ N) (o : OrdinalSet r)
    (im : I ∈ N) (a : Cof N r I) : Regular N I := by
  refine ⟨cof_initial W rm im a,a.1,W.diagonal im,?_⟩
  rintro K k ⟨g,gm,G₁,G₂⟩
  obtain ⟨f,fm,F₁,F₂⟩ := a.2.1
  have km := W.down im k
  let T₁ := pairSep (fun x z => CeilingAt I r f g x z ∧ ∀ y ∈ z, ¬CeilingAt I r f g x y) K r
  have v := ((two fm gm).cons rm).cons im
  have m : T₁ ∈ N := relation W km rm v _
    ((capTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up
      (parameter v 3).up.up Slot.new.up Slot.new).and
      (Test.every W Slot.new (capTest W (parameter v 0).up.up.up (parameter v 1).up.up.up
        (parameter v 2).up.up.up (parameter v 3).up.up.up Slot.new.up.up Slot.new).not))
  have all (x) (xk : x ∈ K) : ∃ z ∈ r, CeilingAt I r f g x z := by
    obtain ⟨j,p,w⟩ := G₁.2 _ xk
    have u := (pair_mem_prod.mp (G₁.1 p)).2
    obtain ⟨l,t,h⟩ := prior_bound W rm o a fm F₁ u im
    obtain ⟨y,b,d⟩ := F₁.2 _ u
    have yr := (pair_mem_prod.mp (F₁.1 b)).2
    have ex : ∃ z ∈ r, (l = z ∨ l ∈ z) ∧ (y = z ∨ y ∈ z) := by
      rcases o.2.2 _ t _ yr with e|e|e
      · exact ⟨_,yr,.inr e,.inl rfl⟩
      · exact ⟨_,yr,.inl e,.inl rfl⟩
      exact ⟨_,t,.inl rfl,.inr e⟩
    obtain ⟨z,e,lz,yz⟩ := ex
    refine ⟨z,e,?_⟩
    intro j' _ c i _ q y' _ u'
    have eq := w _ c
    subst j'
    rcases q with rfl|q
    · exact Preserve.through o e (.inl (d _ u')) yz
    exact Preserve.through o e (.inr (h i q _ u')) lz
  have fn : IsFunc K r T₁ := by
    refine ⟨rel_sub,?_⟩
    intro x u
    obtain ⟨z,p,w⟩ := o.least (all _ u)
    exact ⟨z,rel_pair.mpr ⟨u,p⟩,fun _ t => w _ (rel_pair.mp t).2⟩
  apply a.2.2 _ k
  refine ⟨_,m,fn,?_⟩
  intro b t
  obtain ⟨i,l,y,u,m₁,q⟩ := F₂ b t
  obtain ⟨x,w,j,p,c,v⟩ := G₂ i l
  obtain ⟨z,d,_⟩ := fn.2 _ w
  obtain ⟨_,zr,h,_⟩ := rel_pair.mp d
  exact ⟨_,w,_,zr,d,Preserve.through o zr q (h _ p c _ l v _ u m₁)⟩

theorem lower_regular (W : Space M) (s : M ⊆ N) (im : I ∈ M) (a : Regular N I) :
    Regular M I := by
  refine ⟨⟨a.1.1,?_⟩,a.1.1,W.diagonal im,?_⟩
  · rintro j k ⟨f,m,t⟩
    exact a.1.2 _ k ⟨_,s m,t⟩
  rintro j k ⟨f,m,t⟩
  exact a.2.2.2 _ k ⟨_,s m,t⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
