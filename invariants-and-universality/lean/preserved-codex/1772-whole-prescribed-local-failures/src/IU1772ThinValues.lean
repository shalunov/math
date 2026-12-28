import IU1772ThinGeneric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem val_restrict {Q : InternalForcing N} {G : Set P.Conditions} {H : Set Q.Conditions}
    (inc : ∀ p ∈ G, ∃ q ∈ H, q.val = p.val) (rev : ∀ q ∈ H, ∃ p ∈ G, p.val = q.val)
    (a : ZFSet.{u}) : val P G a = val Q H a := by
  apply ZFSet.ext
  intro x
  rw [mem_val,mem_val]
  constructor
  · rintro ⟨b,p,k,l,rfl⟩
    obtain ⟨q,h,e⟩ := inc _ l
    exact ⟨b,q,by rw [e]; exact k,h,val_restrict inc rev b⟩
  rintro ⟨b,q,k,l,rfl⟩
  obtain ⟨p,h,e⟩ := rev _ l
  exact ⟨b,p,by rw [e]; exact k,h,(val_restrict inc rev b).symm⟩
termination_by a.rank
decreasing_by all_goals exact child_rank k

def Reads (Q : InternalForcing N) (H : Set Q.Conditions) (Np : ZFSet.{u})
    (A : ZFSet.{u}) :=
  ∀ X ∈ Np, ∃ R ∈ N, ∀ x ∈ A, x ∈ X ↔ ∃ q ∈ H, pair x q.val ∈ R

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

theorem values (σ : ZFSet.{u}) : val P₀ G σ = val Q₀ H₀ σ :=
  val_restrict (P := P₀) (Q := Q₀)
    (fun p hp => ⟨⟨_,fiber_condition d₀ hi lbl gen B p hp⟩,hp,rfl⟩)
    (fun q hq => ⟨ori q,hq,rfl⟩) σ

theorem presentation (ha : A ∈ M) : Reads Q₀ H₀ (extension P₀ G) A := by
  intro X xm
  obtain ⟨R,m,_,rd⟩ := reading P₀ B gen ha xm
  refine ⟨_,ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀ m,?_⟩
  intro x hx
  rw [rd x hx]
  exact ⟨fun ⟨p,gp,e⟩ => ⟨⟨_,fiber_condition d₀ hi lbl gen B p gp⟩,gp,e⟩,
    fun ⟨q,hq,e⟩ => ⟨ori q,hq,e⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
