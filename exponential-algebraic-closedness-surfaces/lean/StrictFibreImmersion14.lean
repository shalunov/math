module
public import StrictEtaleConsumer14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Normal14
open Count.HP.Path.Relative
variable {n d : ℕ} {V W : Set (Point n)} {R : Point n → Prop}

theorem dimension_of_coordinates (hc : ClosedG V) (hi : Irred V)
    (lo : AtLeast V coords d) (up : ¬AtLeast V coords (d+1)) : trdeg ℂ (RegularRing V)=d := by
  apply with_generic hi
  intro K _ _ _ q hq
  let e := genericAffineEquiv hq
  have eq : trdeg ℂ (RegularRing V) = trdeg ℂ (Algebra.adjoin ℂ (ran q coords)) :=
    le_antisymm (trdeg_le_of_injective e.toAlgHom e.injective) (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  rw [eq]
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (Algebra.adjoin ℂ (ran q coords))
  have hb' := hb.algebraMap_comp (A := totalField q)
  rw [← hb.cardinalMk_eq_trdeg,hb'.cardinalMk_eq_trdeg,degree_eq_rank]
  exact le_antisymm (rank_bound hq up) (rank_low hc hq
    (fun i => ⟨_,_,Poly.x i,Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩) lo)

theorem open_immersion_of_trdeg (hc : ClosedG V) (hi : Irred V) (degree : trdeg ℂ (RegularRing V)=d) :
    ∃ f, Principal V (ImmersionAt d V) f := by
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  obtain ⟨s,g,inj,int⟩ := exists_integral_inj_algHom_of_fg ℂ (RegularRing V)
  let _ : Algebra (BP s) (RegularRing V) := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP s) (RegularRing V) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let _ : FaithfulSMul (BP s) (RegularRing V) := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP s) (RegularRing V) := ⟨int⟩
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (BP s)
  have eq := hb.cardinalMk_eq_trdeg.symm.trans (hb.algebraMap_comp (A := RegularRing V)).cardinalMk_eq_trdeg
  obtain rfl : s=d := by simpa [BP,degree] using eq
  exact principal_of_places hc (fun z => normalized_analytic_places z)

theorem coords_fixed (h : ∃ x,∀p∈W,p.1=x) : AtLeast W coords d ↔ AtLeast W Prod.snd d := by
  obtain ⟨x,hx⟩ := h
  constructor
  · rintro ⟨s,dom⟩
    have right (i : Fin d) : ∃ j : Fin n,s i=Sum.inr j := by
      cases e : s i with
      | inr j => exact ⟨j,rfl⟩
      | inl j =>
        exfalso
        let f (u : Vec d) := u i + (-x j)
        have pol : Poly f := (Poly.x i).add (Poly.c _)
        have vanish (p) (hp : p∈W) : f (fun t=>coords p (s t))=0 := by
          change coords p (s i)+ -x j=0
          rw [e,show coords p (.inl j)=p.1 j from rfl,hx p hp,add_neg_cancel]
        have no := dom f pol vanish (fun _=>x j+1)
        change x j+1+-x j=0 at no
        apply one_ne_zero (α := ℂ)
        linear_combination no
    choose j hj using right
    let t : Fin d ↪ Fin n := ⟨j,fun a b hab => s.injective (by rw [hj a,hj b,hab])⟩
    refine ⟨t,?_⟩
    intro f hf zero
    apply dom f hf
    intro p hp
    simp only [hj,coords,Sum.elim_inr]
    exact zero p hp
  · rintro ⟨s,dom⟩
    exact ⟨s.trans ⟨Sum.inr,Sum.inr_injective⟩,dom⟩

theorem fibre_immersion_principal (h : FiberModel V R W) : ∃ f, Principal W (ImmersionAt (n-2) W) f :=
  open_immersion_of_trdeg h.closed h.irred (dimension_of_coordinates h.closed h.irred
    ((coords_fixed h.fixed).mpr h.codim.1) (fun hi=>h.codim.2 ((coords_fixed h.fixed).mp hi)))

end EAC.ResultI.Normal14
end
