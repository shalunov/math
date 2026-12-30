import B2OverlapWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

theorem checked_slice (ι : Inclusion V N₀) :
    takeBits N₀ (ι.j x) (ι.j n) (ι.j a) ↔ takeBits V x n a := by
  constructor
  · intro h j
    simpa only [ι.mem] using h (ι.j j)
  intro h j
  constructor
  · intro p
    obtain ⟨i,k,rfl⟩ := (ι.members _ _).mp p
    rw [ι.mem,ι.mem]
    exact (h _).mp k
  rintro ⟨p,q⟩
  obtain ⟨i,k,rfl⟩ := (ι.members _ _).mp p
  exact (ι.mem _ _).mpr ((h _).mpr ⟨k,(ι.mem _ _).mp q⟩)

theorem checked_section_entry (ι : Inclusion V N₀) (h : sectionEntry V T x y n f) :
    sectionEntry N₀ (ι.j T) (ι.j x) (ι.j y) (ι.j n) (ι.j f) := by
  obtain ⟨a,b,_,_,_,s,t,rfl,rfl,rfl,m⟩ := h
  have j := (ι.mem _ _).mpr m
  simp only [ι.ordered] at j
  exact ⟨_,_,_,_,_,(checked_slice ι).mpr s,(checked_slice ι).mpr t,rfl,rfl,rfl,j⟩

theorem ordinalProjection.up (ι : Inclusion V N₀) (h : ordinalProjection V γ T x y) :
    ordinalProjection N₀ (ι.j γ) (ι.j T) (ι.j x) (ι.j y) := by
  obtain ⟨f,m,b⟩ := h
  have p := lift_map ι m
  rw [ι.natural] at p
  refine ⟨_,p,?_⟩
  intro n i
  obtain ⟨j,k,rfl⟩ := (Reading.digit ι _).mp i
  obtain ⟨w,t,u,v⟩ := b _ k
  refine ⟨_,lift_map ι t,?_,checked_section_entry ι v⟩
  intro z l
  obtain ⟨a,h,rfl⟩ := (ι.members _ _).mp l
  exact (ι.mem _ _).mpr (u _ h)

end IU13B2.Dyadic.InternalTree.Loom
