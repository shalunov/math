import IU1772SingularsCofinal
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
theorem survives (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (V : Space N) (sub : M ⊆ N) (tm : t ∈ M) (is' : Infinite M s)
    (st : Next M s t) (p : Initial N t) : Regular N t := by
  have sm := W.down tm st.1
  have inf := next_inf is' st
  have it := self_index V (sub tm) ⟨p,inf.2⟩
  obtain ⟨w,r⟩ := omega W om o
  have idx := self_index W om w
  have sq := shell_bound W H idx w.1 (omega_high o) (fun _ l => small_square W H idx r l)
  have js := self_index W sm is'
  have b := large_square W H om o idx w.1 (fun _ l => l) sq js is'.1.1 (digits_sub o is')
  obtain ⟨X,xm,F,m,k,c⟩ := charts W H om o tm is' st
  refine ⟨p,p.1,V.diagonal (sub tm),?_⟩
  rintro I h ⟨f,fm,cf⟩
  have im := W.down tm h
  have z := times W im sm sm sm (previous W tm st h) (identity_below W sm (fun _ a => a))
  have cap := lift_injection sub (compose_injections W (W.prod im sm) (W.prod sm sm) sm z b)
  have ijs := indexed_below V (indexed_part V it p.1 st.1) (sub (W.prod im sm)) cap
  have a := chart_cover V it ijs fm cf (sub xm) (sub m) k c
  exact p.2 _ st.1 (compose_injections V (sub tm) ijs.1 (sub sm) a cap)

theorem strict_next (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (V : Space N) (sub : M ⊆ N) (rm : r ∈ M) (h : Singular N r)
    (ar : a ∈ r) (ia : Infinite M a) (ab : Next M a b) : b ∈ r := by
  have i : Initial M r := ⟨h.1.1.1,fun _ j k => h.1.1.2 _ j (lift_injection sub k)⟩
  have l := next_below i ab ar
  by_cases k : b = r
  · subst b
    exact (not_regular h (survives W H om o V sub rm ia ab h.1.1)).elim
  exact ord_cut ab.2.1.1 i.1 l k

def Width (M N a : ZFSet.{u}) :=
  ∃ b ∈ M, Next M a b ∧
    (PowerSize N a b ∨ ∃ c ∈ M, Next M b c ∧ PowerSize N a c)

theorem strong (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (V : Space N) (sub : M ⊆ N) (rm : r ∈ M) (h : Singular N r)
    (width : ∀ a ∈ r, Infinite N a → Width M N a) : StrongLimit N r := by
  have bounds (a) (ar : a ∈ r) (ia : Infinite N a) : ∃ b ∈ r, PowerSize N a b := by
    have i : Infinite M a := ⟨⟨ia.1.1,fun _ j k => ia.1.2 _ j (lift_injection sub k)⟩,ia.2⟩
    obtain ⟨b,_,ab,p⟩ := width _ ar ia
    have br := strict_next W H om o V sub rm h ar i ab
    rcases p with p|⟨c,_,bc,p⟩
    · exact ⟨_,br,p⟩
    exact ⟨_,strict_next W H om o V sub rm h br (next_inf i ab) bc,p⟩
  intro a ar ia
  by_cases z : FiniteOrdinal a
  · have u := digits_sub o h.1
    obtain ⟨j,rfl⟩ := finite_digit z
    have on' := sub om
    obtain ⟨i,reg⟩ := omega V on' o
    have or' : O ∈ r := by
      by_cases k : O = r
      · exact (not_regular h (k ▸ reg)).elim
      exact ord_cut o.1 h.1.1.1 u k
    obtain ⟨b,br,p⟩ := bounds O or' i
    exact small_power V (sub rm) h.1 (V.down on' (o.mem j)) on'
      (fun _ m => o.1.1 _ (o.mem j) _ m) br p
  obtain ⟨b,br,p⟩ := bounds _ ar ⟨ia,z⟩
  exact small_power V (sub rm) h.1 (sub (W.down rm ar)) (sub (W.down rm ar))
    (fun _ m => m) br p
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end
