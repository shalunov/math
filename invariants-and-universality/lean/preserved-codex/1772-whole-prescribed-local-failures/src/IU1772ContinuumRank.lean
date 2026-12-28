import IU1772NumbersSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Ranked (M F : ZFSet.{u}) :=
  ∀ p ∈ F, split M p fun x a =>
    OrdinalSet a ∧ ∀ y ∈ x, ∃ b ∈ a, pair y b ∈ F

def Certifies (M x F : ZFSet.{u}) :=
  Ranked M F ∧ ∃ a ∈ M, pair x a ∈ F

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def rankTest (hf : Slot ctx f) : Test ctx (fun w => Ranked M (f w)) :=
  Test.every W hf (splitTest W Slot.new
    (fun w x a => OrdinalSet a ∧ ∀ y ∈ x, ∃ b ∈ a, pair y b ∈ f w.2)
    ((Test.ordinal W Slot.new).and
      (Test.every W Slot.new.up (Test.someIn W Slot.new.up
        (Test.edge W Slot.new.up Slot.new hf.up.up.up.up.up)))))
def certTest (hx : Slot ctx x) (hf : Slot ctx f) :
    Test ctx (fun w => Certifies M (x w) (f w)) :=
  (rankTest W hf).and (Test.ex (Test.edge W hx.up Slot.new hf.up))
end

theorem rank_bound (h : Ranked M F) (p : pair x a ∈ F) : x.rank ≤ a.rank := by
  induction x using ZFSet.inductionOn generalizing a with
  | _ x ih =>
    have l := (split_iff.mp (h _ p)).2.2.2
    apply rank_le_iff.mpr
    intro y k
    obtain ⟨b,s,r⟩ := l y k
    exact (ih y k r).trans_lt (rank_lt_of_mem s)

theorem ord_cover (W : Space M) (tm : T ∈ M) (tr : Transitive T) :
    ∃ r ∈ M, OrdinalSet r ∧ ∀ a ∈ T, OrdinalSet a → a ∈ r := by
  obtain ⟨r,rm,p⟩ := select W tm (two tm tm) (Test.ordinal W input)
  refine ⟨r,rm,⟨?_,?_,?_⟩,fun _ h o => (p _).mpr ⟨h,o⟩⟩
  · intro a l b k
    obtain ⟨s,h⟩ := (p _).mp l
    exact (p _).mpr ⟨tr _ s k,h.sub k⟩
  · intro a l
    exact ((p _).mp l).2.1
  intro a h b k
  have u := ((p a).mp h).2
  have v := ((p b).mp k).2
  by_cases q : a = b
  · exact .inr (.inl q)
  rcases comparable u v with s|s
  · exact .inl (ord_cut u v s q)
  · exact .inr (.inr (ord_cut v u s (Ne.symm q)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
