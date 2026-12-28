import IU1772ReachDepth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


theorem Quiet.raw (h : Quiet P G m x) : ¬ Deep m x := by
  rw [Quiet] at h
  exact h.1

theorem Quiet.read (h : Quiet P G m x) : ¬ Deep m (val P G x) := by
  rw [Quiet] at h
  exact h.2.1

theorem Quiet.down (h : Quiet P G m x) (p : y ∈ x) : Quiet P G m y := by
  rw [Quiet] at h
  exact h.2.2 _ p

theorem Quiet.first (h : Quiet P G m x) (p : pair y z ∈ x) : Quiet P G m y :=
  ((h.down p).down (show ({y} : ZFSet.{u}) ∈ pair y z from mem_pair.mpr (.inl rfl))).down
    (mem_singleton.mpr rfl)

theorem Quiet.second (h : Quiet P G m x) (p : pair y z ∈ x) : Quiet P G m z :=
  ((h.down p).down (show ({y,z} : ZFSet.{u}) ∈ pair y z from mem_pair.mpr (.inr rfl))).down
    (mem_pair.mpr (.inr rfl))

theorem Quiet.raise (h : Quiet P G m x) (r : m ≤ k') : Quiet P G k' x := by
  induction r with
  | refl => exact h
  | step _ ih =>
    clear h
    induction x using ZFSet.inductionOn with
    | _ x h =>
      rw [Quiet]
      exact ⟨fun z => ih.raw (lower z),fun z => ih.read (lower z),
        fun _ k => h _ k (ih.down k)⟩

theorem grow (h : ∀ y ∈ x, Quiet P G m y) : Quiet P G (m+1) x := by
  rw [Quiet]
  refine ⟨?_,?_,fun _ k => (h _ k).raise (Nat.le_succ _)⟩
  · rintro ⟨_,y,k,l⟩
    exact (h _ k).raw l
  rintro ⟨_,y,k,l⟩
  obtain ⟨τ,p,e,_,rfl⟩ := (mem_val P G _ _).mp k
  have s := (h _ e).down (show ({τ} : ZFSet.{u}) ∈ pair τ p.val from mem_pair.mpr (.inl rfl))
  exact (s.down (mem_singleton.mpr rfl)).read l

theorem Quiet.double (h : Quiet P G m x) (k : Quiet P G m y) :
    Quiet P G m ({x,y} : ZFSet.{u}) := by
  rw [Quiet]
  exact ⟨fun t => thin_two (deep_wide t),fun t => thin_value (deep_wide t),
    fun _ l => (mem_pair.mp l).elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ k)⟩

theorem Quiet.singleton (h : Quiet P G m x) : Quiet P G m {x} := by
  have e : ({x,x} : ZFSet.{u}) = {x} := by ext; simp
  exact e ▸ h.double h

theorem Quiet.ordered (h : Quiet P G m x) (k : Quiet P G m y) :
    Quiet P G m (pair x y) := h.singleton.double (h.double k)

theorem ordinal_quiet (o : OrdinalSet x) : Quiet P G m x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [Quiet]
    refine ⟨fun h => pair_not_ordinal o (deep_wide h).2.1,?_,fun _ l => ih _ l (o.sub l)⟩
    intro h
    obtain ⟨_,_,p,_,_⟩ := (mem_val P G _ _).mp (deep_wide h).1
    exact pair_not_ordinal o p

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
