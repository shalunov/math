import Allocation224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

/-- The entire residual RK condition for the induced pointwise stabilizer. -/
def Residual (M : Model.{u}) (J H b K T U : M.obj) :=
  let L := diff M J K
  let Q := induced M J H L
  ∃ g, IU224.Maps M T (orbits M L Q) g ∧
    IU224.push M T (orbits M L Q) g U = law M L Q (IU224.restrict M L b)

/-- Full-cone conclusion prior to effective majority extraction. -/
theorem forward_common (ad : AD M) (z : ZeroOne M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (ps : Preserves M I G a)
    (act : Action M J H) (p₀ : Preserves M J H b) (co : CompactOn M J H)
    (rk : IU224.RK M I G a e J H b d T U) :
    ∃ A₀ K Δ, Allocation M I G J H A₀ K Δ ∧
      (∀ i, M.mem i A₀ → Common M b (read M Δ i) (IU222FO.row M a i)) ∧
      Residual M J H b K T U := by
  obtain ⟨f,hf,ex⟩ := rk
  have m := fair ad z
  obtain ⟨p,C,pr,c,s,n⟩ := normalized ad z decomp ci cj li lj u ha hb act p₀ co hf ex
  obtain ⟨g,hg,w⟩ := old_map m decomp ci cj ha act co hf u c pr
    (fun t ht => let ⟨O,_,h⟩ := n t ht; ⟨O,h⟩)
  obtain ⟨t,ht⟩ := large_point u c
  obtain ⟨_,_,h⟩ := n _ ht
  have eq := equivariant m ci ha src ps act hf (s _ ht) h (w _ ht)
  obtain ⟨a₀,a₁⟩ := allocate act pr eq
  refine ⟨_,_,_,a₀,a₁,?_⟩
  unfold Residual
  rw [old_mask]
  exact ⟨g,hg,residual ad z ci cj li lj u ha hb act p₀ hf ex c w⟩

end Joined224
