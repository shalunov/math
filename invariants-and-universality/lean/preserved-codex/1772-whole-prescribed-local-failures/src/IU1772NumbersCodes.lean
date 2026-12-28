import IU1772NumbersTransfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem baseline (W : Space M) (H : Hyp M D L) (h : Arithmetic M n t) (nt : Next M n t) :
    ∃ X, Pow M n X ∧ Below M t X := by
  obtain ⟨D,dn,_,u⟩ := h.room
  have inf : Infinite M n := by
    refine ⟨h.reg.1,?_⟩
    intro p
    obtain ⟨a,ha,l⟩ := p.2.1 ⟨_,dn,rfl⟩
    obtain ⟨b,hb,z⟩ := larger W (W.down h.idx.1 dn) dn u h.idx.1 h.reg ha
    rcases l.2.2 b hb with a|a
    · exact mem_asymm z a
    subst b
    exact mem_asymm z z
  obtain ⟨s,_,ns,X,xm,r,f,fm,m,b⟩ := H.gch _ h.idx.1 inf
  have st := ZFSet.ext fun x => Iff.intro
    (fun k => next_below nt.2.1 ns nt.1 (x := x) k)
    (fun k => next_below ns.2.1 nt ns.1 (x := x) k)
  subst s
  have pc : Pow M n X := by
    refine ⟨xm,fun z => ⟨fun k => ⟨W.down xm k,?_⟩,fun k =>
      (r z k.1).mpr (fun _ l => k.2 l)⟩⟩
    exact fun _ l => (r z (W.down xm k)).mp k _ l
  exact ⟨X,pc,section_below W (Indexed.power W H h.idx pc) h.tm fm ⟨m.1,b⟩⟩

def RowCode (N n t R X f j y : ZFSet.{u}) :=
  ∃ g ∈ N, Injects n t g ∧ ∀ i ∈ n, ∀ z ∈ t, pair i z ∈ g →
    pair j z ∈ R ∧ ∀ u ∈ X, pair z u ∈ f → ∀ k ∈ n, (pair i k ∈ y ↔ k ∈ u)

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def codeTest (hn : Slot ctx a) (ht : Slot ctx t) (hr : Slot ctx r) (hx : Slot ctx x)
    (hf : Slot ctx f) (hj : Slot ctx j) (hy : Slot ctx y) :
    Test ctx (fun w => RowCode M (a w) (t w) (r w) (x w) (f w) (j w) (y w)) :=
  Test.ex ((Test.inj W hn.up ht.up Slot.new).and
    (Test.every W hn.up (Test.every W ht.up.up
      ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
        ((Test.edge W hj.up.up.up Slot.new hr.up.up.up).and
          (Test.every W hx.up.up.up
            ((Test.edge W Slot.new.up Slot.new hf.up.up.up.up).imp
              (Test.every W hn.up.up.up.up
                ((Test.edge W Slot.new.up.up.up Slot.new hy.up.up.up.up.up).iff
                  (Test.mem Slot.new Slot.new.up))))))))))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
