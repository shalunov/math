import IU1772SuccessorCut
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
local notation "D₂" => inputAt d₁ je jk
local notation "N₂" => Inputs.next D₂
local notation "X₂" => InternalForcing.carrier N₂
local notation "Y₂" => InternalForcing.orderCode N₂
include je jk


omit jk in
theorem successor_ord : OrdinalSet (insert j j) := by
  have s := after_sub d₁ je
  refine ⟨?_,fun _ h => d₁.ord.2.1 _ (s h),fun _ h _ l => d₁.ord.2.2 _ (s h) _ (s l)⟩
  intro a m b k
  apply mem_insert_of_mem
  rcases mem_insert_iff.mp m with rfl|l
  · exact k
  exact d₁.ord.2.1 _ je _ l _ k

theorem unpacked (p : pair a f ∈ C₂) :
    pair (pair a (trim j t f)) (trim {j} t f) ∈ X₂ ∧ trim j t f ∪ trim {j} t f = f := by
  have s := after_sub d₁ je
  obtain ⟨_,m,h,g⟩ := (stage_iff d₁ I₁ s).mp p
  obtain ⟨_,v,eq⟩ := split_short d₁.space d₁.nm d₁.tm J₀ h m
  have q := restrict_stage d₁ s J₀ (d₁.ord.sub je) (fun _ => mem_insert_of_mem _) p
  exact ⟨(D₂).carrier.mpr ⟨q,v,Legal.cut (g j (mem_insert _ _) K jk)⟩,eq⟩

theorem packed (q : pair (pair a f) g ∈ X₂) :
    pair a (f ∪ g) ∈ C₂ ∧ trim j t (f ∪ g) = f ∧ trim {j} t (f ∪ g) = g := by
  have s := after_sub d₁ je
  have o := d₁.ord.sub je
  obtain ⟨p,b,m⟩ := (D₂).carrier.mp q
  obtain ⟨pa,y,u,l⟩ := (stage_iff d₁ J₀ (fun _ => d₁.ord.1 _ je _)).mp p
  obtain ⟨r,fm,sf⟩ := short_iff.mp y
  obtain ⟨v,gm,sg⟩ := short_iff.mp b
  have k := apart u v
  have sm : SmallIn M n (f ∪ g) := small_union d₁.space d₁.nm d₁.reg fm gm sf sg
  have sub : f ∪ g ⊆ entries (insert j j) t := by
    intro x hx
    rcases mem_union.mp hx with b|b
    · obtain ⟨i,h,a,w,rfl⟩ := mem_prod.mp (u b)
      exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ h,w⟩
    obtain ⟨i,h,a,w,rfl⟩ := mem_prod.mp (v b)
    exact pair_mem_prod.mpr ⟨mem_insert_iff.mpr (.inl (mem_singleton.mp h)),w⟩
  refine ⟨(stage_iff d₁ I₁ s).mpr
    ⟨pa,short_iff.mpr ⟨?_,d₁.space.union fm gm,sm⟩,sub,?_⟩,k⟩
  · intro x h
    obtain ⟨i,vv,a,w,rfl⟩ := mem_prod.mp (sub h)
    exact pair_mem_prod.mpr ⟨s vv,w⟩
  intro i h K' ki
  rcases mem_insert_iff.mp h with rfl|ij
  · have same := (d₁.schedule.1.2 i je).unique ki jk
    subst K'
    unfold Admitted
    rw [k.1]
    have r {x} (b : pair i x ∈ f ∪ g) : pair i x ∈ g :=
      (mem_union.mp b).resolve_left fun p => mem_irrefl _ (pair_mem_prod.mp (u p)).1
    exact fun _ a x => ⟨(m _ a (r x)).1,fun _ b y => (m _ a (r x)).2 _ b (r y)⟩
  have a := l i ij _ ki
  have r {x} (b : pair i x ∈ f ∪ g) : pair i x ∈ f :=
    (mem_union.mp b).resolve_right fun p => mem_irrefl _ ((mem_singleton.mp
      (pair_mem_prod.mp (v p)).1) ▸ ij)
  have c := trim_twice (t := t) (f := f ∪ g) (show i ⊆ j from fun _ => o.1 _ ij _)
  rw [k.1] at c
  unfold Admitted
  rw [← c]
  exact fun _ p x => ⟨(a _ p (r x)).1,fun _ b y => (a _ p (r x)).2 _ b (r y)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
