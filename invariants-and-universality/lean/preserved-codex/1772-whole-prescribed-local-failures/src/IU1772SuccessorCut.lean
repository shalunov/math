import IU1772PlacementSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem split_short (W : Space M) (hn : n ∈ M) (tm : t ∈ M)
    (jm : j ∈ M) (s : f ⊆ entries (insert j j) t)
    (h : f ∈ Short M n (entries e t)) :
    trim j t f ⊆ entries j t ∧ trim {j} t f ∈ support M n t j ∧
      trim j t f ∪ trim {j} t f = f := by
  refine ⟨fun _ m => (mem_inter.mp m).2,trim_small W hn (singleton_mem W jm) tm h,?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_union]
  refine ⟨fun k => k.elim (fun m => (mem_inter.mp m).1) (fun m => (mem_inter.mp m).1),?_⟩
  intro m
  obtain ⟨i,h,a,l,rfl⟩ := mem_prod.mp (s m)
  rcases mem_insert_iff.mp h with rfl|k
  · exact .inr (trim_read.mpr ⟨m,mem_singleton.mpr rfl,l⟩)
  exact .inl (trim_read.mpr ⟨m,k,l⟩)

theorem apart (s : f ⊆ entries j t) (h : g ⊆ entries {j} t) :
    trim j t (f ∪ g) = f ∧ trim {j} t (f ∪ g) = g := by
  constructor
  · apply ZFSet.ext
    intro z
    constructor
    · intro p
      obtain ⟨m,x⟩ := mem_inter.mp p
      refine (mem_union.mp m).resolve_right ?_
      intro q
      obtain ⟨i,l,a,_,rfl⟩ := mem_prod.mp (h q)
      rw [mem_singleton.mp l] at x
      exact mem_irrefl _ (pair_mem_prod.mp x).1
    exact fun m => mem_inter.mpr ⟨mem_union.mpr (.inl m),s m⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro p
    obtain ⟨m,x⟩ := mem_inter.mp p
    refine (mem_union.mp m).resolve_left ?_
    intro q
    obtain ⟨i,l,a,_,rfl⟩ := mem_prod.mp x
    rw [mem_singleton.mp l] at q
    exact mem_irrefl _ (pair_mem_prod.mp (s q)).1
  exact fun m => mem_inter.mpr ⟨mem_union.mpr (.inr m),h m⟩

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁
variable (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "J₀" => Space.down (Iteration.space d₁) (Iteration.em d₁) je
local notation "Q₁" => Prefix.stage d₁ J₀
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => guest M t C₁ K
local notation "H₁" => pull M (prod t t) C₁ (host M t P.carrier)
local notation "U₁" => wire M (prod t t) C₁ R j
local notation "I₁" => insert_mem (Iteration.space d₁) J₀ J₀
local notation "Q₂" => Prefix.stage d₁ I₁
local notation "C₂" => InternalForcing.carrier Q₂
local notation "O₂" => InternalForcing.orderCode Q₂


theorem inputAt (jk : pair j K ∈ B₀) : Inputs Q₁ n t j U₁ F₁ H₁ :=
  ⟨d₁.space,d₁.nm,d₁.tm,J₀,wire_mem d₁.space (d₁.space.prod d₁.tm d₁.tm)
      (Q₁).carrier_mem d₁.rm J₀,
    guest_mem d₁.space d₁.tm (Q₁).carrier_mem (books_iff.mp (pair_mem_prod.mp
      (d₁.schedule.1.1 jk)).2).2.1,pull_mem d₁.space (d₁.space.prod d₁.tm d₁.tm)
        (Q₁).carrier_mem (host_mem d₁.space d₁.tm P.carrier_mem)⟩

theorem after_sub (je : j ∈ e) : insert j j ⊆ e :=
  fun _ m => (mem_insert_iff.mp m).elim (fun q => q.symm ▸ je) (fun k => d₁.ord.1 _ je _ k)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
