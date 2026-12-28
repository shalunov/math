import IU1772CompatChain
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ)

theorem sign_union {im : i ∈ M} (s : i ⊆ e) (o : OrdinalSet i)
    (p : pair a f ∈ (Prefix.stage d im).carrier) (q : pair b g ∈ (Prefix.stage d im).carrier)
    (r : Joint P a b)
    (w : ∀ j ∈ e, ∀ x ∈ letters t, ∀ y ∈ letters t,
      pair j x ∈ f → pair j y ∈ g → pair j y ∈ f) :
    Joint (Prefix.stage d im) (pair a f) (pair b g) := by
  obtain ⟨z,zm,l,k⟩ := r
  obtain ⟨_,u,v,_⟩ := (stage_iff d im s).mp p
  obtain ⟨_,h,m,_⟩ := (stage_iff d im s).mp q
  obtain ⟨fs,fm,fb⟩ := short_iff.mp u
  obtain ⟨gs,gm,gb⟩ := short_iff.mp h
  have W := d.space
  have sm : f ∪ g ∈ Short M n (entries e t) := short_iff.mpr
    ⟨fun _ h => (mem_union.mp h).elim (fun m => fs m) (fun m => gs m),W.union fm gm,
      small_union W d.nm d.reg fm gm fb gb⟩
  have a₁ : f ⊆ f ∪ g := fun _ b => mem_union.mpr (.inl b)
  have a₂ : g ⊆ f ∪ g := fun _ b => mem_union.mpr (.inr b)
  have t : pair z (f ∪ g) ∈ (Prefix.stage d im).carrier := by
    refine assemble d s o zm sm (fun _ a => (mem_union.mp a).elim (fun b => v b) (fun b => m b)) ?_
    intro j ji x xt r y yt r'
    rcases mem_union.mp r with u|u <;> rcases mem_union.mp r' with b|b
    · exact ⟨_,_,p,l,a₁,u,b⟩
    · exact ⟨_,_,p,l,a₁,u,w _ (s ji) _ xt _ yt u b⟩
    · exact ⟨_,_,p,l,a₁,w _ (s ji) _ yt _ xt b u,b⟩
    · exact ⟨_,_,q,k,a₂,u,b⟩
  exact ⟨_,t,(stage_order d t p).mpr ⟨l,a₁⟩,(stage_order d t q).mpr ⟨k,a₂⟩⟩

theorem stage_groups (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (hi : i ∈ D) (te : Next M t e) (g : Groups P t e)
    {jm : j ∈ M} (s : j ⊆ e) (o : OrdinalSet j) :
    Groups (Prefix.stage d jm) t e := by
  have W := d.space
  intro v a m
  have parts (i) : ∃ x f, v i = pair x f := by
    obtain ⟨x,_,f,_,k⟩ := mem_prod.mp (bounded d (m i))
    exact ⟨x,f,k⟩
  choose x f eq using parts
  have l (i) : pair (x i) (f i) ∈ (Prefix.stage d jm).carrier := eq i ▸ m i
  have p (i) := (pair_mem_prod.mp (bounded d (l i))).1
  have q (i) := (pair_mem_prod.mp (bounded d (l i))).2
  have k : Encoded M (fun i => pair (x i) (f i)) := by rw [← funext eq];exact a
  obtain ⟨u,w⟩ := unpack W d.em P.carrier_mem (short_ground d) p q k
  have cn := signed_scheme W h c dt hi te w q
  refine consequence ((g _ u p).combine W c cn) ?_
  intro y z l'
  rw [eq y,eq z]
  exact sign_union d s o (l y) (l z) l'.1 l'.2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
end
