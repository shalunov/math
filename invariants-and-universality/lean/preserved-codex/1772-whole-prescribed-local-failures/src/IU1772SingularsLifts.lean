import IU1772SingularsSuccessors
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Chart (M s z F : ZFSet.{u}) :=
  ∃ a ∈ M, Step z a ∧ Injects a s F

theorem charts (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (tm : t ∈ M) (is' : Infinite M s) (st : Next M s t) :
    ∃ X ∈ M, ∃ F ∈ M, IsFunc t X F ∧
      ∀ z ∈ t, ∀ g, pair z g ∈ F → Injects (insert z z) s g := by
  have sm := W.down tm st.1
  have os := digits_sub o is'
  have ix := self_index W sm is'
  have jt := self_index W tm (next_inf is' st)
  obtain ⟨X,pc⟩ := W.power (W.prod tm sm)
  have idx := Indexed.power W H (Indexed.product W H jt ix) pc
  let A := pairSep (Chart M s) t X
  have v := two sm tm
  have am : A ∈ M := relation W tm pc.1 v _ (Test.ex
    ((Test.Step W Slot.new.up.up Slot.new).and
      (Test.inj W Slot.new (parameter v 0).up.up.up Slot.new.up)))
  have tot : ∀ z ∈ t, ∃ f ∈ X, pair z f ∈ A := by
    intro z l
    have zm := W.down tm l
    obtain ⟨f,m,g⟩ := add_one W sm zm (previous W tm st l) om o os
    have fx : f ∈ X := by
      refine (pc.2 _).mpr ⟨m,?_⟩
      intro a k
      obtain ⟨x,w,y,p,rfl⟩ := mem_prod.mp (g.1.1 k)
      have xt : x ∈ t := (mem_insert_iff.mp w).elim (fun k => k.symm ▸ l)
        (fun k => st.2.1.1.1 _ l _ k)
      exact pair_mem_prod.mpr ⟨xt,p⟩
    have a : Step z (insert z z) :=
      ⟨mem_insert _ _,fun _ k => mem_insert_of_mem _ k,fun _ k => (mem_insert_iff.mp k).symm⟩
    exact ⟨_,fx,rel_pair.mpr ⟨l,fx,_,insert_mem W zm zm,a,g⟩⟩
  obtain ⟨F,m,k,p⟩ := selected_fn W tm idx am tot
  refine ⟨_,pc.1,_,m,k,?_⟩
  intro z _ g l
  obtain ⟨a,_,step,w⟩ := (rel_pair.mp (p _ _ l)).2.2
  exact step_one step ▸ w
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end
