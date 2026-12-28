import IU1772AlgebraContinuity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem trace_club (W : Space N) (h : Arithmetic N n t) (um : U ∈ N) (tu : t ⊆ U)
    (rm : R ∈ N) (ops : ∀ r ∈ R, Single r) (rb : Below N R n)
    (xm : X ∈ N) (xu : X ⊆ U) (xb : Below N X n) :
    ∃ C ∈ N, Club t C ∧ ∀ i ∈ C, ∀ x ∈ t, x ∈ i ↔ x ∈ hull N U R X i := by
  obtain ⟨D,d,j,k⟩ := h.room
  have idx := high_index W h.tm h.rt h.nt d
  let Z := traces N U R X t
  have zm : Z ∈ N := traces_mem W um rm xm h.tm
  have b : Thin.Bounded t Z := by
    intro i it
    have m := hull_mem W um rm xm (W.down h.tm it)
    have s := size W h um tu rm ops rb xm xu xb it
    have l := inter_mem W m h.tm
    have p := small_sub W h.tm ⟨n,h.nt,h.reg.1.1,s⟩ l (fun _ q => (mem_inter.mp q).1)
    obtain ⟨z,zt,q⟩ := small_bound W idx h.rt l (fun _ u => (mem_inter.mp u).2) p
    exact ⟨z,zt,fun _ xt e => q (mem_inter.mpr ⟨mem_sep.mpr ⟨tu xt,(rel_pair.mp e).2.2⟩,xt⟩)⟩
  refine ⟨_,limits_mem W h.tm zm,closure_club W h.tm h.rt h.nt h.reg d k zm b,?_⟩
  intro i l x xt
  obtain ⟨it,g,ne,r⟩ := mem_sep.mp l
  have iu : i ⊆ U := fun _ q => tu (h.rt.1.1.1 _ it _ q)
  refine ⟨fun q => start_sub N R X iu q,?_⟩
  intro p
  obtain ⟨y,yi,q⟩ := limit_hull W um rm xm xu (W.down h.tm it) iu
    (h.rt.1.1.sub it) ⟨ne,g⟩ p
  exact r _ yi _ xt (rel_pair.mpr ⟨h.rt.1.1.1 _ it _ yi,xt,(mem_sep.mp q).2⟩)

theorem hit (W : Space N) (h : Arithmetic N n t) (um : U ∈ N) (tu : t ⊆ U)
    (rm : R ∈ N) (ops : ∀ r ∈ R, Single r) (rb : Below N R n)
    (xm : X ∈ N) (xu : X ⊆ U) (xb : Below N X n)
    (rows : HitsClubs M N n t e T) (read : TrueTrims N n t e T) (je : j ∈ e) :
    ∃ i ∈ t, pair j i ∈ T ∧ Cof M i n ∧ Cof N i n ∧
      ∃ Y ∈ N, Y ⊆ U ∧ Model U R X Y ∧ Below N Y n ∧ (∀ x ∈ t, x ∈ i ↔ x ∈ Y) := by
  obtain ⟨C,cm,c,v⟩ := trace_club W h um tu rm ops rb xm xu xb
  obtain ⟨i,k,m,p⟩ := rows j je C cm c
  have it := c.1 k
  exact ⟨i,it,p,m,read _ je _ it p,_,hull_mem W um rm xm (W.down h.tm it),
    fun _ a => (mem_sep.mp a).1,⟨seed_sub N R i xu,hull_closed N U R X i⟩,
    size W h um tu rm ops rb xm xu xb it,v _ k⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
