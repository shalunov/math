import IU1772StationsSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem ground_part (W : Space M) (h : Hyp M D L) {m : Nat} (l : Tower N L m U) :
    ∃ V, Indexed M V ∧ Tower M L m V ∧ ∀ x ∈ M, x ∈ U → x ∈ V := by
  induction m generalizing U with
  | zero =>
    have e : U = L := l
    exact ⟨L,base_index W h,rfl,fun _ _ k => e ▸ k⟩
  | succ m ih =>
    obtain ⟨X,p,q⟩ := l
    obtain ⟨Y,i,r,s⟩ := ih p
    obtain ⟨V,v⟩ := W.power i.1
    exact ⟨V,Indexed.power W h i v,⟨Y,r,v⟩,
      fun _ k l => (v.2 _).mpr ⟨k,fun _ b => s _ (W.down k b) (((q.2 _).mp l).2 b)⟩⟩

def HighEnough (P : InternalForcing M) (L U χ : ZFSet.{u}) :=
  L ∈ χ ∧ Infinite M χ ∧ Regular M χ ∧ SmallIn M χ P.carrier ∧ SmallIn M χ U ∧
  ∃ s ∈ M, L ∈ s ∧ Infinite M s ∧ Below M (prod s s) s ∧ Next M s χ

theorem ample (W : Space M) (H : Hyp M D L) (o : Digits O) (om : O ∈ M)
    (ol : O ⊆ L) (hp : Indexed M P.carrier) (u : Indexed M U) :
    ∃ χ ∈ M, HighEnough P L U χ := by
  obtain ⟨s,sm,ls,si,sq,χ,cm,c,i,r,x,y⟩ := high_base W H om o ol hp u
  exact ⟨χ,cm,i.1.1.1 _ c.1 _ ls,i,r,x,y,s,sm,ls,si,sq,c⟩

theorem shared_height (B : GroundZF M) (W : Space M) (H : Hyp M D L)
    (gen : Generic P G) (ip : Indexed M P.carrier)
    (tr : AllIndexed M (extension P G)) (up : PowerStep M (extension P G))
    (om : O ∈ M) (o : Digits O) (ol : O ⊆ L) (cm : χ ∈ M)
    (tc : t ∈ L) (nt : n ∈ t) (p : HighEnough P L U χ)
    (um : U ∈ M) (ut : Transitive U) :
    Stable (extension P G) χ ∧ U ⊆ sectionH (extension P G) χ := by
  obtain ⟨lc,i,r,c,b,s,sm,ls,si,sq,k⟩ := p
  have h := regular_lift B W gen cm r (i.1.1.1 _ lc _ tc) nt ip c
  have os : O ⊆ s := fun _ m => si.1.1.1 _ ls _ (ol m)
  have a := stable W H B gen tr up om o os sm si sq cm k i h
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  obtain ⟨d,w,v,x⟩ := b
  exact ⟨a,fun _ b => (section_iff (generic_space B gen)).mpr
    ⟨U,sub um,ut,b,d,w,v,lift_injection sub x⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
