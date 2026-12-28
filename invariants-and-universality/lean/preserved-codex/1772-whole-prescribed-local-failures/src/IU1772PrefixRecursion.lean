import IU1772PrefixRule
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem restrict_history :
    current M D V l i (part i V f) = current M D V l i f := by
  apply ZFSet.ext
  intro x
  apply mem_sep.trans
  refine Iff.trans (and_congr_right fun _ => ?_) mem_sep.symm
  unfold BeforeAt split
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h j m Y y q => h j m Y y (part_pair.mpr ⟨q,m,y⟩),
    fun h j m Y y q => h j m Y y (part_pair.mp q).1⟩

theorem produce (W : Space M) (em : e ∈ M) (o : OrdinalSet e)
    (dm : D ∈ M) (pv : Pow M D V) (iv : Indexed M V)
    (tm : t ∈ M) (om : O ∈ M) (rm : R ∈ M) (bm : B₀ ∈ M) (zm : Z ∈ M)
    (b : IsFunc e Z B₀) (hm : H ∈ M) :
    ∃ f ∈ M, Governed e V f (Step M D V t O R B₀ H) := by
  apply recursive W em o iv (defined_step W em dm pv.1 tm om rm bm hm)
  intro i ie f fm _
  have im := W.down em ie
  have cm := current_mem W dm pv.1 (letters_mem W tm) im fm
  have am := order_mem W cm om
  obtain ⟨K,k,_⟩ := b.2 i ie
  have km := W.down zm (pair_mem_prod.mp (b.1 k)).2
  have um := wire_mem W (W.prod tm tm) cm rm im
  have gm := guest_mem W tm cm km
  have pm := pull_mem W (W.prod tm tm) cm hm
  have m := gate_mem W dm cm am um gm pm tm im
  exact ⟨_,(pv.2 _).mpr ⟨m,fun _ h => (mem_sep.mp h).1⟩,
    _,cm,rfl,_,am,rfl,K,km,k,(action_iff W tm im cm rm km hm).mpr rfl⟩

theorem read_step (W : Space M) (em : e ∈ M) (tm : t ∈ M)
    (rm : R ∈ M) (b : IsFunc e Z B₀) (hm : H ∈ M)
    (h : Governed e V f (Step M D V t O R B₀ H))
    (ie : i ∈ e) (ik : pair i K ∈ B₀) (iy : pair i Y ∈ f) :
    let C := current M D V (letters t) i f
    Y = action M D t i C (pairSep (StepLe M O) C C) R K H := by
  obtain ⟨C,cm,eq,A,_,rfl,K',km,k,s⟩ := h.2 i ie Y iy
  rw [restrict_history] at eq
  have u := (b.2 i ie).unique k ik
  subst K' C
  exact (action_iff W tm (W.down em ie) cm rm km hm).mp s

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
