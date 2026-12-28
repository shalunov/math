import IU1772CeilingView
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem compressed (W : Space N) (cm : χ ∈ N) (sm : s ∈ N)
    (low : ∀ b ∈ χ, Below N b s) (um : U ∈ N) (h : SmallIn N χ U) : Below N U s := by
  obtain ⟨b,k,_,r⟩ := h
  exact compose_injections W um (W.down cm k) sm r (low _ k)

theorem root_view (W : Space N) (cm : χ ∈ N) (sm : s ∈ N)
    (low : ∀ b ∈ χ, Below N b s) (p : Pow N (prod s s) Y) (m : x ∈ sectionH N χ) :
    ∃ z ∈ prod s Y, ∃ i ∈ s, View N s z x x i := by
  obtain ⟨U,u,t,h,l⟩ := (section_iff W).mp m
  obtain ⟨f,fm,j⟩ := compressed W cm sm low u l
  obtain ⟨i,k,_⟩ := j.1.2 _ h
  have is' := (pair_mem_prod.mp (j.1.1 k)).2
  let r := pairSep (Link U f) s s
  have v := two u fm
  have rm : r ∈ N := relation W sm sm v _
    (linkTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new)
  have ry : r ∈ Y := (p.2 _).mpr ⟨rm,fun _ q => rel_sub q⟩
  exact ⟨_,pair_mem_prod.mpr ⟨is',ry⟩,i,is',i,W.down sm is',r,rm,rfl,U,u,f,fm,t,j,k,k,
    fun _ a _ b => ⟨fun q => (rel_pair.mp q).2.2,fun q => rel_pair.mpr ⟨a,b,q⟩⟩⟩

theorem choose_views (W : Space N) (cm : χ ∈ N) (sm : s ∈ N)
    (low : ∀ b ∈ χ, Below N b s) (p : Pow N (prod s s) Y)
    (idx : Indexed N (prod s Y)) (am : a ∈ N) (sub : a ⊆ sectionH N χ) :
    ∃ F ∈ N, Single F ∧ ∀ x ∈ a, ∃ z ∈ prod s Y, pair x z ∈ F ∧ ∃ i ∈ s, View N s z x x i := by
  let R := pairSep (fun x z => ∃ i ∈ s, View N s z x x i) a (prod s Y)
  have v := two sm cm
  have r : R ∈ N := relation W am idx.1 v _
    (Test.someIn W (parameter v 0).up.up
      (viewTest W (parameter v 0).up.up.up Slot.new.up Slot.new.up.up Slot.new.up.up Slot.new))
  obtain ⟨F,fm,one,b,all⟩ := choose_relation W am idx r
  refine ⟨F,fm,one,?_⟩
  intro x h
  obtain ⟨z,k,l⟩ := root_view W cm sm low p (sub h)
  obtain ⟨y,yc,q⟩ := all _ h _ k (rel_pair.mpr ⟨h,k,l⟩)
  exact ⟨y,yc,q,(rel_pair.mp (b _ _ q)).2.2⟩

theorem cover (B : GroundZF M) {G : Set P.Conditions} (gen : Generic P G)
    (m : a ∈ extension P G) : ∃ V ∈ extension P G, Transitive V ∧ a ∈ V := by
  obtain ⟨σ,sm,h,rfl⟩ := (mem_extension P G _).mp m
  obtain ⟨A,am,l,c⟩ := (certified P B sm).mpr h
  have nm := (ground_space P B).prod am P.carrier_mem
  have n : HereditaryName P (prod A P.carrier) := by
    apply (hereditaryName_iff P _).mpr
    intro e k
    obtain ⟨x,xa,p,pc,rfl⟩ := mem_prod.mp k
    exact ⟨x,⟨p,pc⟩,rfl,closed_sound P c xa⟩
  obtain ⟨p,g⟩ := gen.nonempty
  have mem {τ} (k : τ ∈ A) : val P G τ ∈ val P G (prod A P.carrier) :=
    (mem_val P G _ _).mpr ⟨τ,p,pair_mem_prod.mpr ⟨k,p.property⟩,g,rfl⟩
  refine ⟨_,(mem_extension P G _).mpr ⟨_,nm,n,rfl⟩,?_,mem l⟩
  intro x hx y hy
  obtain ⟨τ,_,u,_,rfl⟩ := (mem_val P G _ _).mp hx
  obtain ⟨ρ,_,v,_,rfl⟩ := (mem_val P G _ _).mp hy
  obtain ⟨w,k,_,_,e⟩ := c _ (pair_mem_prod.mp u).1 _ v
  exact mem ((pair_inj.mp e).1.symm ▸ k)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
