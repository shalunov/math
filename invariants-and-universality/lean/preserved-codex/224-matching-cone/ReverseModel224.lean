import Integrate224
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
variable {n k l : N M} {A₀ Δ Z : M.obj}
variable {x x' y' w' g : M.obj}

/-- The three clauses with the source sublist named A₀ and the outer
    ultrafilter named U. -/
def Matching (M : Model.{u}) (I G a J H b T U : M.obj) :=
  ∃ A₀ K Δ, Allocation M I G J H A₀ K Δ ∧ Legal M A₀ Δ a b ∧ Residual M J H b K T U

theorem reverse_matching (ad : AD M) (z : ZeroOne M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (src : Action M I G) (act : Action M J H) (p₀ : Preserves M J H b)
    (match₀ : Matching M I G a J H b T U) :
    IU224.RK M I G a e J H b d T U := by
  obtain ⟨A₀,K,Δ,a₀,leg,g,hg,ex⟩ := match₀
  obtain ⟨k,q⟩ := ci
  have hf := insertion_maps ad (e:=k) q src act hb p₀ a₀ hg
  refine ⟨_,hf,sufficient ad z ⟨k,q⟩ cj li lj u ha hb ?_⟩
  intro E _ full
  obtain ⟨C,c,s,p⟩ := old_integrate ad cj a₀.2.1 act hb full ex
  refine ⟨C,c,s,fun t ht => ?_⟩
  obtain ⟨w,hw,l⟩ := p _ ht
  have hv := hg.1 _ (s _ ht)
  have dw := degMap.mpr ((IU224.rep_iff (induced_action act (mask_sub _ _)) hv _).mp hw).1
  unfold NewFull at l
  apply (independent_join (e:=k) q a₀ l).imp
  intro r hr h
  have hZ := sample_valid ha hr G
  have dx := draw_degrees M I a r
  have hx := (IU224.rep_iff src hZ _).mpr
    ⟨degMap.mp dx,by rw [IU224.sample,sameDraw ha hr]⟩
  have eq := insert_read src act hb p₀ a₀ hZ hv
    (fill_mix hx dx hw dw (draw_joins (e:=k) q a₀ leg w r) H)
  change M.mem (read M (inserting M I G J H b T A₀ K Δ g)
    (M.ordered t (IU224.sample M I G a r))) E
  rwa [inserted_at (s _ ht) hZ,eq]

end Joined224
