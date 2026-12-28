import IU1772PrefixProjection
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

theorem alphabet (W : Space M) (c : Capacity M n t e) :
    Indexed M (entries e t) := by
  have b := c.mid W
  have l : Fits M e (insert t t) :=
    (c.top W).sub W c.upper.tm (insert_mem W b.1 b.1)
      (fun _ k => (mem_insert_iff.mp k).elim (fun q => q.symm ▸ c.upper.nt)
        (fun q => c.upper.rt.1.1.1 _ c.upper.nt _ q))
  have p := c.join W (c.top W) (c.join W l b)
  exact indexed_below W (c.index W) p.1 p.2

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁
theorem closure (H : Hyp M D L) (c : Capacity M n t e) (closed : ClosedAt P n)
    (sm : s ∈ M) (so : OrdinalSet s) (se : s ⊆ e) :
    ClosedAt (stage d₁ sm) n := by
  intro I hi v enc cmp
  have W := d₁.space
  have m := W.down d₁.nm hi
  have sum : Summable M I n := fun {_ _} hu hr =>
    regular_sum W H c.lower.idx d₁.reg hu hr hi
  have all (i) : ∃ a : P.Conditions, ∃ f, (v i).val = pair a.val f ∧
      pair a.val f ∈ (stage d₁ sm).carrier := by
    obtain ⟨a,h,f,_,k⟩ := mem_prod.mp (bounded d₁ (v i).property)
    exact ⟨⟨_,h⟩,f,k,k ▸ (v i).property⟩
  choose a f mem using all
  have data (i) := (stage_iff d₁ sm se).mp (mem i).2
  have info (i) := short_iff.mp (data i).2.1
  have m' : Encoded M (fun i => pair (a i).val (f i)) := (funext (fun i => (mem i).1)) ▸ enc
  obtain ⟨ca,cf⟩ := unpack W m P.carrier_mem (short_ground d₁)
    (fun i => (a i).property) (fun i => (data i).2.1) m'
  have le {i j} (q : (stage d₁ sm).le (v i) (v j)) :
      P.le (a i) (a j) ∧ f j ⊆ f i := by
    unfold InternalForcing.le at q
    rw [(mem i).1,(mem j).1] at q
    exact (stage_order d₁ (mem i).2 (mem j).2).mp q
  obtain ⟨b,l⟩ := closed I hi a ca (fun i j => (cmp i j).imp (fun h => (le h).1) (fun h => (le h).1))
  have ix := alphabet W c
  obtain ⟨u,um,k⟩ := Encoded.merge W m ix.1 cf (fun i => (info i).1)
  have su := Merged.small W m ix sum cf (fun i => (info i).1)
    (fun i => (info i).2.2) k
  have sub (i) : f i ⊆ u := fun _ h => (k _).mpr ⟨_,h⟩
  have hu : u ∈ Short M n (entries e t) := by
    refine short_iff.mpr ⟨?_,um,su⟩
    intro z hz
    obtain ⟨i,p⟩ := (k _).mp hz
    exact (info i).1 p
  have valid : pair b.val u ∈ (stage d₁ sm).carrier := by
    refine assemble d₁ se so b.property hu ?_ ?_
    · intro z hz
      obtain ⟨i,p⟩ := (k _).mp hz
      exact (data i).2.2.1 p
    intro j _ x _ hx y _ hy
    obtain ⟨i,p⟩ := (k _).mp hx
    obtain ⟨r,q⟩ := (k _).mp hy
    rcases cmp i r with h|h
    · exact ⟨_,_,(mem i).2,l i,sub i,p,(le h).2 q⟩
    exact ⟨_,_,(mem r).2,l r,sub r,(le h).2 p,q⟩
  refine ⟨⟨_,valid⟩,?_⟩
  intro i
  unfold InternalForcing.le
  rw [(mem i).1]
  exact (stage_order d₁ valid (mem i).2).mpr ⟨l i,sub i⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
