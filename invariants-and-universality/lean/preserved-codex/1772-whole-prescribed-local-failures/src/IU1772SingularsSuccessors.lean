import IU1772SingularsSize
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
theorem next_inf (ia : Infinite M a) (ab : Next M a b) : Infinite M b :=
  ⟨ab.2.1,fun k => ia.2 ⟨ia.1.1,k.2.2 _ ab.1,fun _ l => k.2.2 _ (ab.2.1.1.1 _ ab.1 _ l)⟩⟩

theorem ground_successor (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (bm : b ∈ M) (ia : Infinite M a) (ab : Next M a b) : Regular M b := by
  obtain ⟨inf,reg⟩ := omega W om o
  have ix := self_index W om inf
  have ja := self_index W (W.down bm ab.1) ia
  have jb := self_index W bm (next_inf ia ab)
  have sq := shell_bound W H ix inf.1 (omega_high o) (fun _ k => small_square W H ix reg k)
  have s := digits_sub o ia
  have k := large_square W H om o ix inf.1 (fun _ l => l) sq ja ia.1.1 s
  exact regular_next_square W H om o s ja k jb ab

theorem transferred (p : Preserves M N) (bm : b ∈ M) (q : Regular M b) :
    Regular N b := by
  exact ⟨(p.1 _ bm).mp q.1,p.2 _ bm q.1.1 _ bm q.2⟩

theorem next_regular (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (p : Preserves M N) (bm : b ∈ M) (ia : Infinite N a) (ab : Next N a b) :
    Regular N b :=
  transferred p bm (ground_successor W H om o bm
    ⟨(p.1 _ (W.down bm ab.1)).mpr ia.1,ia.2⟩ ((p.next W.down bm).mpr ab))

theorem not_regular (h : Singular N r) (m : Regular N r) : False := by
  obtain ⟨i,k,q⟩ := h.2
  exact m.2.2.2 _ k q.2.1

theorem before_limit (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (p : Preserves M N) (rm : r ∈ M) (h : Singular N r)
    (k : a ∈ r) (ia : Infinite N a) (ab : Next N a b) : b ∈ r := by
  have s := next_below h.1.1 ab k
  by_cases w : b = r
  · subst b
    exact (not_regular h (next_regular W H om o p rm ia ab)).elim
  exact ord_cut ab.2.1.1 h.1.1.1 s w
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end
