import IU1772ContinuumSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem digit_finite (o : Digits O) (i : Nat) : FiniteOrdinal (num.{u} i) := by
  induction i with
  | zero =>
    exact ⟨o.1.sub (o.mem 0),fun ⟨x,h,_⟩ => (notMem_empty x h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  | succ j ih =>
    refine ⟨o.1.sub (o.mem _),fun _ => ⟨_,(num_step j).1,num_step j⟩,?_⟩
    exact fun _ l => ((num_step j).2.2 _ l).elim
      (fun k => ih.2.2 _ k) (fun e => e.symm ▸ ih.2.1)

theorem digits_sub (o : Digits O) (ir : Infinite N r) : O ⊆ r := by
  rcases comparable o.1 ir.1.1 with l|l
  · exact l
  by_cases k : r = O
  · exact k.symm ▸ l
  obtain ⟨j,w⟩ := (o.2 _).mp (ord_cut ir.1.1 o.1 l k)
  exact (ir.2 (w.symm ▸ digit_finite o j)).elim

theorem omega_high (o : Digits O) : High O O := by
  intro x k
  obtain ⟨i,rfl⟩ := (o.2 x).mp k
  exact ⟨_,o.mem (i+1),(num_step i).1⟩

theorem finite_bound (o : Digits O) (i : Nat) (fn : IsFunc r O f) (l : num i ⊆ r) :
    ∃ y ∈ O, ∀ j ∈ num i, ∀ z, pair j z ∈ f → z ∈ y := by
  induction i with
  | zero => exact ⟨_,o.mem 0,fun _ k => (notMem_empty _ k).elim⟩
  | succ k ih =>
    obtain ⟨y,yo,b⟩ := ih (fun _ m => l ((num_step k).2.1 _ m))
    obtain ⟨x,p,u⟩ := fn.2 _ (l (num_step k).1)
    have xo := (pair_mem_prod.mp (fn.1 p)).2
    obtain ⟨w,m,a,d⟩ := join_cut o.1 (omega_high o) yo xo
    refine ⟨w,m,?_⟩
    intro j h z q
    rcases (num_step k).2.2 _ h with jh|rfl
    · exact o.1.2.1 _ m _ a _ (b j jh z q)
    · exact (u _ q).symm ▸ d

theorem omega (W : Space N) (om : O ∈ N) (o : Digits O) :
    Infinite N O ∧ Regular N O := by
  have no (r) (l : r ∈ O) : ¬ ∃ f ∈ N, Cofinal r O f := by
    rintro ⟨f,_,q,c⟩
    obtain ⟨i,rfl⟩ := (o.2 r).mp l
    obtain ⟨y,m,k⟩ := finite_bound o i q (fun _ a => a)
    obtain ⟨j,h,z,_,p,d⟩ := c _ m
    have a := k _ h _ p
    rcases d with rfl|d
    · exact mem_asymm a a
    exact mem_asymm a d
  have init : Initial N O := by
    refine ⟨o.1,?_⟩
    rintro i l ⟨f,m,q⟩
    exact no _ l (inverse_cofinal W om l m q)
  refine ⟨⟨init,?_⟩,init,o.1,W.diagonal om,no⟩
  intro h
  obtain ⟨j,e⟩ := finite_digit h
  exact mem_asymm (o.mem j) (e ▸ o.mem j)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end
