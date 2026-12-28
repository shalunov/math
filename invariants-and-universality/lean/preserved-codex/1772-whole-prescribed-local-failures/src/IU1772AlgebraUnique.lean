import IU1772AlgebraLeast
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def SeparateKeys (F K : ZFSet.{u}) := ∀ x y i, pair x i ∈ F → pair y i ∉ K

def Safe (U Z i x : ZFSet.{u}) :=
  pair i x ∈ Z ∧ ∀ y ∈ U, pair i y ∈ Z → x = y

theorem safety (W : Space N) (nm : n ∈ N) (um : U ∈ N)
    (rm : R ∈ N) (fm : F ∈ N) (km : K ∈ N)
    (f : Injects X n F) (k : Injects (prod R (prod n n)) n K)
    (sep : SeparateKeys F K) (ops : ∀ r ∈ R, Single r) :
    ∃ Z ∈ N, Z ⊆ prod n U ∧ Progress n U R F K Z ∧ Single Z := by
  obtain ⟨Z,zm,sub,b,least,step⟩ := least_graph W nm um rm fm km
  let Y := pairSep (Safe U Z) n U
  have w := two um zm
  have ym : Y ∈ N := relation W nm um w _
    ((Test.edge W Slot.new.up Slot.new (parameter w 1).up.up).and
      (Test.every W (parameter w 0).up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter w 1).up.up.up).imp
          (Test.eq Slot.new.up Slot.new))))
  have l : Y ⊆ Z := by
    intro z h
    obtain ⟨_,_,_,_,rfl,p⟩ := mem_pairSep.mp h
    exact p.1
  have good : Progress n U R F K Y := by
    intro i im x xu h
    refine rel_pair.mpr ⟨im,xu,b i im x xu (expand_mono l h),?_⟩
    intro y _ g
    rcases h with a|⟨r,rr,j,_,m,_,u,d,_,e,_,jd,me,dx⟩
    · rcases step _ _ g with c|⟨_,_,_,_,_,_,c,_⟩
      · exact f.2 _ _ _ a c
      exact (sep _ _ _ a c).elim
    rcases step _ _ g with c|⟨s,_,h,_,k',_,v,d',du,e',eu,hd,ke,dy⟩
    · exact (sep _ _ _ c u).elim
    obtain ⟨rfl,eq⟩ := pair_inj.mp (k.2 _ _ _ u v)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have a := (rel_pair.mp jd).2.2.2 d' du hd
    have c := (rel_pair.mp me).2.2.2 e' eu ke
    subst d' e'
    exact ops _ rr _ _ _ dx dy
  have p := least Y ym (fun _ h => rel_sub h) good
  exact ⟨Z,zm,sub,b,fun _ _ _ h g =>
    (rel_pair.mp (p h)).2.2.2 _ (pair_mem_prod.mp (sub g)).2 g⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
