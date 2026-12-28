import IU1772AlgebraUnion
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

def Generated (N U R X i x : ZFSet.{u}) :=
  ∀ Y ∈ N, Model U R X Y → i ⊆ Y → x ∈ Y

def hull (N U R X i : ZFSet.{u}) := ZFSet.sep (Generated N U R X i) U

section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d e : α → ZFSet.{u}}
variable (W : Space N)
include W

def generatedTest (hu : Slot ctx a) (hr : Slot ctx b) (hx : Slot ctx c)
    (hi : Slot ctx d) (hz : Slot ctx e) :
    Test ctx (fun v => Generated N (a v) (b v) (c v) (d v) (e v)) :=
  ((modelTest W hu.up hr.up hx.up Slot.new).imp
    ((subTest W hi.up Slot.new).imp (Test.mem hz.up Slot.new))).all
end

theorem hull_mem (W : Space N) (um : U ∈ N) (rm : R ∈ N) (xm : X ∈ N) (im : i ∈ N) :
    hull N U R X i ∈ N :=
  let v := ((two xm im).cons rm).cons um
  sep_mem W um v _ (generatedTest W (parameter v 0) (parameter v 1)
    (parameter v 2) (parameter v 3) input)

theorem hull_closed (N U R X i : ZFSet.{u}) : Invariant U R (hull N U R X i) := by
  intro r m x a y b z c e
  refine mem_sep.mpr ⟨c,?_⟩
  intro Y ym h l
  exact h.2 _ m x ((mem_sep.mp a).2 _ ym h l) y ((mem_sep.mp b).2 _ ym h l) _ c e

theorem seed_sub (N R i : ZFSet.{u}) (xu : X ⊆ U) : X ⊆ hull N U R X i :=
  fun _ k => mem_sep.mpr ⟨xu k,fun _ _ h _ => h.1 k⟩

theorem start_sub (N R X : ZFSet.{u}) (iu : i ⊆ U) : i ⊆ hull N U R X i :=
  fun _ k => mem_sep.mpr ⟨iu k,fun _ _ _ s => s k⟩

theorem monotone (N U R X : ZFSet.{u}) (ij : i ⊆ j) :
    hull N U R X i ⊆ hull N U R X j := by
  intro x k
  obtain ⟨m,l⟩ := mem_sep.mp k
  exact mem_sep.mpr ⟨m,fun _ a h s => l _ a h (fun _ u => s (ij u))⟩

theorem size (W : Space N) (h : Arithmetic N n t) (um : U ∈ N) (tu : t ⊆ U)
    (rm : R ∈ N) (ops : ∀ r ∈ R, Single r) (rb : Below N R n)
    (xm : X ∈ N) (xu : X ⊆ U) (xb : Below N X n) (it : i ∈ t) :
    Below N (hull N U R X i) n := by
  obtain ⟨D,d,j,k⟩ := h.room
  have im := W.down h.tm it
  have u : X ∪ i ⊆ U := fun _ p => (mem_union.mp p).elim (fun b => xu b)
    (fun b => tu (h.rt.1.1.1 _ it _ b))
  obtain ⟨Y,ym,_,⟨l,c⟩,s⟩ := small_model W h.idx um rm ops (W.union xm im) u h.sq
    (h.sum W xm im xb (h.bound _ it)) rb d (h.reg.1.1.1 _ d _ k) (fun e => mem_irrefl _ (e ▸ k))
  exact restrict_below W (hull_mem W um rm xm im) ym h.idx.1
    (fun _ p => (mem_sep.mp p).2 Y ym ⟨fun _ q => l (mem_union.mpr (.inl q)),c⟩
      (fun _ q => l (mem_union.mpr (.inr q)))) s

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
