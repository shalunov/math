import IU1772ObservationsReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def agreeOn (N t U L F : ZFSet.{u}) :=
  pairSep (fun k p => split N p fun i j =>
    ∀ x ∈ U, pair k x ∈ L → (pair i x ∈ F ↔ pair j x ∈ F)) t (prod t t)

theorem agree_mem (V : Space N) (tm : t ∈ N) (um : U ∈ N) (lm : L ∈ N) (fm : F ∈ N) :
    agreeOn N t U L F ∈ N := by
  have r := (two lm fm).cons um
  exact relation V tm (V.prod tm tm) r _ (splitTest V Slot.new
    (fun (w : ZFSet.{u} × ZFSet.{u} × _) i j =>
      ∀ x ∈ U, pair w.2.1 x ∈ L → (pair i x ∈ F ↔ pair j x ∈ F))
    (Test.every V (parameter r 0).up.up.up.up
      ((Test.edge V Slot.new.up.up.up.up Slot.new (parameter r 1).up.up.up.up.up).imp
        ((Test.edge V Slot.new.up.up Slot.new (parameter r 2).up.up.up.up.up).iff
          (Test.edge V Slot.new.up Slot.new (parameter r 2).up.up.up.up.up)))))

theorem agree_iff (V : Space N) (tm : t ∈ N) {f : El t → ZFSet.{u}} (q : Matrix U F f)
    (kt : k ∈ t) (i j : El t) :
    pair k (pair i.val j.val) ∈ agreeOn N t U L F ↔
      f i ∩ payload U L k = f j ∩ payload U L k := by
  rw [agreeOn,rel_pair,split_iff,and_iff_right kt,
    and_iff_right (pair_mem_prod.mpr ⟨i.property,j.property⟩),
    and_iff_right (V.down tm i.property),and_iff_right (V.down tm j.property)]
  constructor
  · intro b
    apply ZFSet.ext
    intro x
    rw [mem_inter,mem_inter]
    apply and_congr_left
    intro m
    obtain ⟨u,r⟩ := payload_iff.mp m
    exact (q.read i u).trans ((b _ u r).trans (q.read j u).symm)
  intro eq x xu l
  have xy := payload_iff.mpr ⟨xu,l⟩
  rw [← q.read i xu,← q.read j xu,← @and_iff_left _ (x ∈ f i) xy,← mem_inter,eq,mem_inter,and_iff_left xy]

theorem agree_compare (W : Space M) (V : Space N) (inc : M ⊆ N) (h : Hyp M D Z)
    (dn : D ∈ n) (id : i ∈ D) (a : Arithmetic M n t) (tm : t ∈ N) (um : U ∈ N) (lm : L ∈ N)
    (size : ∀ k ∈ t, Fits M n (payload U L k))
    {v : El t → ZFSet.{u}} (fm : F ∈ N) (q : Matrix U F v)
    (sm : ∀ i, v i ∈ Short M n U) :
    Profiles.Compare N n t (agreeOn N t U L F) := by
  refine ⟨agree_mem V tm um lm fm,?_⟩
  intro k kt
  obtain ⟨xm,b⟩ := size _ kt
  have sub : payload U L k ⊆ U := fun _ u => (payload_iff.mp u).1
  have m := short_mem W a.idx.1 xm
  have y := short_count W h a.idx a.reg dn id xm b
  have u := restricted V tm (inc a.idx.1) (inc xm) fm q sub
    (fun i => transfer_small inc (short_iff.mp (sm i)).2.2)
  refine ⟨_,⟨inc m,lift_injection inc y⟩,_,u,?_,agree_iff V tm q kt⟩
  intro i
  obtain ⟨_,vm,s⟩ := short_iff.mp (sm i)
  have p := inter_mem W vm xm
  exact short_iff.mpr ⟨fun _ l => (mem_inter.mp l).2,p,
    small_sub W a.idx.1 s p (fun _ l => (mem_inter.mp l).1)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
