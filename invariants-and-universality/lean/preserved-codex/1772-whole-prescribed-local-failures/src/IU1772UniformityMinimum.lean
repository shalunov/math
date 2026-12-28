import IU1772UniformityCertificate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Rated (N O C n t U X T j χ V D J k F : ZFSet.{u}) :=
  Label N χ V D J k F ∧ Quality N O C n t U X T j F

def InBest (N O C n t U X T j χ V D J s x : ZFSet.{u}) :=
  ∃ k ∈ s, ∃ F ∈ U, Rated N O C n t U X T j χ V D J k F ∧
    x ∈ F ∧ ∀ l ∈ k, ∀ Y ∈ U, ¬Rated N O C n t U X T j χ V D J l Y

theorem minimum (oc : OrdinalSet χ) (os : OrdinalSet s) (idx : Injects A s J)
    (ex : ∃ k ∈ s, ∃ F ∈ U, Rated N O C n t U X T j χ V D J k F) :
    ∃ F ∈ U, Quality N O C n t U X T j F ∧
      ∀ x, InBest N O C n t U X T j χ V D J s x ↔ x ∈ F := by
  obtain ⟨k,⟨ks,⟨F,fu,r⟩,m⟩,l⟩ := os.least ex
  refine ⟨F,fu,r.2,?_⟩
  intro x
  constructor
  · rintro ⟨i,is',Y,yu,b,xy,g⟩
    have d := l i ⟨is',⟨Y,yu,b⟩,fun _ h ⟨_,q,c⟩ => g _ h _ q c⟩
    subst i
    exact unique_label oc idx b.1 r.1 ▸ xy
  exact fun v => ⟨k,ks,F,fu,r,v,fun _ q _ h p => m _ q ⟨_,h,p⟩⟩
section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d e f g i j k l o p q r s x y : α → ZFSet.{u}}
variable (W : Space N)
include W

def ratedTest (digits : labels ctx) (ho : Slot ctx o) (hc : Slot ctx g) (hn : Slot ctx a)
    (ht : Slot ctx b) (hu : Slot ctx c) (hx : Slot ctx d) (hT : Slot ctx e)
    (hj : Slot ctx j) (hχ : Slot ctx i) (hv : Slot ctx p) (hd : Slot ctx q)
    (hJ : Slot ctx r) (hk : Slot ctx k) (hf : Slot ctx f) :
    Test ctx (fun v => Rated N (o v) (g v) (a v) (b v) (c v) (d v) (e v) (j v)
      (i v) (p v) (q v) (r v) (k v) (f v)) :=
  (labelTest W hχ hv hd hJ hk hf).and (qualityTest W digits ho hc hn ht hu hx hT hj hf)
end


end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
