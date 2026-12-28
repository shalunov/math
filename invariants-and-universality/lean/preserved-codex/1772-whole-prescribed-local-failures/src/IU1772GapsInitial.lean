import IU1772GapsException
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def KeepsRegular (M N : ZFSet.{u}) :=
  ∀ r ∈ M, Regular M r → Regular N r

theorem keep_initial (W : Space M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (V : Space N) (sub : M ⊆ N) (reg : KeepsRegular M N) (nm : n ∈ M)
    (inf : Infinite M n) (rn₀ : Regular M n) (q : NoShort M N n) (rm : r ∈ M) (ir : Initial M r) :
    Initial N r := by
  refine ⟨ir.1,?_⟩
  rintro j l ⟨f,fm,m⟩
  have jm := W.down rm l
  rcases comparable ir.1 inf.1.1 with s|s
  · by_cases k : r = n
    · subst r
      exact (reg n nm rn₀).1.2 j l ⟨_,fm,m⟩
    exact ir.2 _ l ⟨_,q r (ord_cut ir.1 inf.1.1 s k) _ jm _ fm m.1,m⟩
  have rn := reg n nm rn₀
  have nr : Below N r j := ⟨_,fm,m⟩
  obtain ⟨a,⟨ar,b,k⟩,_⟩ := ir.1.least (d := fun a => Below M j a)
    ⟨j,l,identity_below W jm (fun _ u => u)⟩
  have am := W.down rm ar
  have ia : Initial M a :=
    ⟨ir.1.sub ar,fun i im c => k _ im (compose_injections W jm am (W.down am im) b c)⟩
  have z := compose_injections V (sub rm) (sub jm) (sub am) nr (lift_injection sub b)
  have na : n ⊆ a := by
    rcases comparable inf.1.1 ia.1 with v|v
    · exact v
    by_cases e : a = n
    · exact fun _ k => e.symm ▸ k
    exact (rn.1.2 _ (ord_cut ia.1 inf.1.1 v e)
      (restrict_below V (sub nm) (sub rm) (sub am) s z)).elim
  have i : Infinite M a := by
    refine ⟨ia,?_⟩
    intro fin
    by_cases e : n = a
    · exact inf.2 (e.symm ▸ fin)
    have p := ord_cut inf.1.1 ia.1 na e
    exact inf.2 ⟨inf.1.1,fin.2.2 _ p,fun _ k => fin.2.2 _ (ia.1.1 _ p _ k)⟩
  obtain ⟨c,cm,t,_⟩ := h.gch a am i
  exact (reg c cm (ground_successor W h om o cm i t)).1.2 _ t.1
    (restrict_below V (sub cm) (sub rm) (sub am) (next_below ir t ar) z)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
