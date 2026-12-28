import IU1772CeilingHistories
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem coded_index (W : Space M) (H : Hyp M D L) (V₀ : Space N)
    (tr : AllIndexed M N) (up : PowerStep M N)
    (i : Indexed M s) (p : Pow N (prod s s) Y) : Indexed N (prod s Y) := by
  have is' := Indexed.product W H i i
  have hm := (tr is').1
  obtain ⟨ym,Z,iz,k⟩ := up ⟨hm,_,is',identity_below V₀ hm (fun _ l => l)⟩ p
  have sm := (tr i).1
  have l := times V₀ sm sm ym (tr iz).1 (identity_below V₀ sm (fun _ h => h)) k
  exact indexed_below V₀ (tr (Indexed.product W H i iz)) (V₀.prod sm ym) l

theorem lift_injection (sub : M ⊆ N) (p : Below M x y) : Below N x y := by
  obtain ⟨f,m,h⟩ := p
  exact ⟨f,sub m,h⟩

theorem tower_size (V₀ : Space N) (sub : M ⊆ N) (up : PowerStep M N)
    (i : Indexed M L) {k : Nat} (p : Tower N L k U) : HasIndex M N U := by
  induction k generalizing U with
  | zero =>
    have e : U = L := p
    subst U
    exact ⟨sub i.1,L,i,identity_below V₀ (sub i.1) (fun _ k => k)⟩
  | succ k ih =>
    obtain ⟨A,h,q⟩ := p
    exact up (ih h) q

theorem high_base (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (ol : O ⊆ L) (hx : Indexed M X) (hy : Indexed M Y) :
    ∃ s ∈ M, L ∈ s ∧ Infinite M s ∧ Below M (prod s s) s ∧
      ∃ χ ∈ M, Next M s χ ∧ Infinite M χ ∧ Regular M χ ∧ SmallIn M χ X ∧ SmallIn M χ Y := by
  obtain ⟨r,rm,lr,ir,_,x,y⟩ := high_bound W H om o ol hx hy
  obtain ⟨s,sm,rs,is',sq⟩ := square_above W H om o rm ir (fun _ k => ir.1.1.1 _ lr _ (ol k))
  obtain ⟨χ,cm,h,i,_⟩ := step_power W H sm is'
  have ls := is'.1.1.1 _ rs _ lr
  have os : O ⊆ s := fun _ k => is'.1.1.1 _ ls _ (ol k)
  have reg := regular_next_square W H om o os (self_index W sm is') sq (self_index W cm i) h
  have sub : r ⊆ χ := fun _ l => i.1.1.1 _ h.1 _ (is'.1.1.1 _ rs _ l)
  have move {a} (k : SmallIn M r a) : SmallIn M χ a := by
    obtain ⟨b,l,w⟩ := k
    exact ⟨b,sub l,w⟩
  exact ⟨s,sm,ls,is',sq,χ,cm,h,i,reg,move x,move y⟩

def Stable (N χ : ZFSet.{u}) :=
  Regular N χ ∧ Transitive (sectionH N χ) ∧ χ ⊆ sectionH N χ ∧
  ClosedShort N χ ∧ PairClosed (sectionH N χ) ∧ ShortGraphs N χ (sectionH N χ)

theorem stable (W : Space M) (H : Hyp M D L) (B : GroundZF M)
    {G : Set P.Conditions} (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (up : PowerStep M (extension P G))
    (om : O ∈ M) (o : Digits O) (os : O ⊆ s) (sm : s ∈ M) (si : Infinite M s)
    (sq : Below M (prod s s) s) (cm : χ ∈ M) (h : Next M s χ)
    (ci : Infinite M χ) (rc : Regular (extension P G) χ) :
    Stable (extension P G) χ := by
  have u := ground_subset_extension P (B.basic.checkFragment P) gen
  have V₀ := generic_space B gen
  have i := self_index W sm si
  obtain ⟨Y,p⟩ := V₀.power (u (W.prod sm sm))
  have idx := coded_index W H V₀ tr up i p
  have l := short_closure B gen (u cm) rc.1.1 h.1 (u om) o os (tr i) (lift_injection u sq)
    (fun _ k => lift_injection u (previous W cm h k)) p idx
  have q := pairs V₀ rc.1.1 h.1 (u om) o (tr i) os l
  exact ⟨rc,section_transitive V₀,ordinals V₀ (u cm) rc.1.1 l,l,q,
    histories V₀ (tr (self_index W cm ci)) rc.1.1 l q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
