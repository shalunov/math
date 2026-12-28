import IU1772PrefixExtension
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁

theorem lift {im : i ∈ M} {jm : j ∈ M} (s : i ⊆ e) (oi : OrdinalSet i) (sub : j ⊆ i)
    (h : pair a f ∈ (stage d₁ im).carrier) (k : pair b g ∈ (stage d₁ jm).carrier)
    (l : pair b a ∈ P.orderCode) (z : trim j t f ⊆ g) :
    let r := pair b (f ∪ g)
    r ∈ (stage d₁ im).carrier ∧ pair r (pair a f) ∈ (stage d₁ im).orderCode ∧
      trim j t (f ∪ g) = g := by
  intro r
  obtain ⟨_,hf,m,_⟩ := (stage_iff d₁ im s).mp h
  obtain ⟨hb,hg,y,_⟩ := (stage_iff d₁ jm (fun _ p => s (sub p))).mp k
  have q := promote d₁ (im := im) s sub k
  have yg := ((stage_iff d₁ im s).mp q).2.2.1
  have a' : f ⊆ f ∪ g := fun _ v => mem_union.mpr (.inl v)
  have b' : g ⊆ f ∪ g := fun _ v => mem_union.mpr (.inr v)
  obtain ⟨cf,fm,pf⟩ := short_iff.mp hf
  obtain ⟨cg,gm,pg⟩ := short_iff.mp hg
  have v : f ∪ g ∈ Short M n (entries e t) := short_iff.mpr
    ⟨fun _ p => (mem_union.mp p).elim (fun h => cf h) (fun h => cg h),
      d₁.space.union fm gm,small_union d₁.space d₁.nm d₁.reg fm gm pf pg⟩
  have eq : trim j t (f ∪ g) = g := by
    apply ZFSet.ext
    intro w
    constructor
    · intro p
      obtain ⟨d,x⟩ := mem_inter.mp p
      exact (mem_union.mp d).elim (fun m => z (mem_inter.mpr ⟨m,x⟩)) id
    · exact fun p => mem_inter.mpr ⟨b' p,y p⟩
  have rmem : r ∈ (stage d₁ im).carrier := by
    refine assemble d₁ s oi hb v
      (fun _ p => (mem_union.mp p).elim (fun v => m v) (fun v => yg v)) ?_
    intro u _ x hx px w hw pw
    by_cases uj : u ∈ j
    · have step {a} (ha : a ∈ letters t) (p : pair u a ∈ f ∪ g) : pair u a ∈ g :=
        eq ▸ (show pair u a ∈ trim j t (f ∪ g) from trim_read.mpr ⟨p,uj,ha⟩)
      exact ⟨_,_,q,P.refl ⟨_,hb⟩,b',step hx px,step hw pw⟩
    have step {a} (p : pair u a ∈ f ∪ g) : pair u a ∈ f :=
      (mem_union.mp p).resolve_right fun v => uj (pair_mem_prod.mp (y v)).1
    exact ⟨_,_,h,l,a',step px,step pw⟩
  exact ⟨rmem,(stage_order d₁ rmem h).mpr ⟨l,a'⟩,eq⟩

theorem stage_zero (dn : D ∈ n) (o : OrdinalSet D)
    (im : i ∈ M) (s : i ⊆ e) (ha : a ∈ P.carrier) :
    pair a ∅ ∈ (stage d₁ im).carrier := by
  have m := empty_mem d₁.space im
  exact (stage_iff d₁ im s).mpr ⟨ha,
    short_iff.mpr ⟨fun _ p => (notMem_empty _ p).elim,m,SmallIn.empty m o dn⟩,
    fun _ p => (notMem_empty _ p).elim,fun _ _ _ _ _ _ p => (notMem_empty _ p).elim⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
