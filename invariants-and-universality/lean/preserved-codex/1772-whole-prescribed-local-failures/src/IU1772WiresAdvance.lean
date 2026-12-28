import IU1772WiresRun
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Settled (C A T f q : ZFSet.{u}) :=
  ∀ x ∈ f, ∀ y ∈ f, Decided C A T (pair x y) q

def progress (M C A T : ZFSet.{u}) :=
  pairSep (fun p q => split M p fun _ f => Settled C A T f q) C C

def settledTest {α : Type (u+1)} {ctx : Env M α} {c a t f p : α → ZFSet.{u}} (W : Space M)
    (hc : Slot ctx c) (ha : Slot ctx a) (ht : Slot ctx t) (hf : Slot ctx f) (hp : Slot ctx p) :
    Test ctx (fun w => Settled (c w) (a w) (t w) (f w) (p w)) :=
  Test.every W hf (Test.every W hf.up (decideTest W hc.up.up ha.up.up ht.up.up
    hp.up.up Slot.new.up Slot.new))

theorem progress_mem (W : Space M) (P : InternalForcing M) (tm : T ∈ M) :
    progress M P.carrier P.orderCode T ∈ M := by
  have v := (two P.carrier_mem P.order_mem).cons tm
  exact relation W P.carrier_mem P.carrier_mem v _
    (splitTest W Slot.new.up (fun w _ f => Settled P.carrier P.orderCode T f w.1)
      (settledTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up
        (parameter v 0).up.up.up.up Slot.new Slot.new.up.up))

theorem small_pairs (W : Space M) (h : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (fm : f ∈ M) (s : SmallIn M n f) : SmallIn M n (prod f f) := by
  obtain ⟨a,an,_,b⟩ := s
  have am := W.down hn.1 an
  obtain ⟨j,jn,o,k⟩ := small_square W h hn reg an
  exact ⟨j,jn,o,compose_injections W (W.prod fm fm) (W.prod am am) (W.down hn.1 jn)
    (times W fm am fm am b b) k⟩

theorem limit_scale (h : Hyp M D L) (s : Scale M D L V) : High D D := by
  intro j jd
  obtain ⟨a,ja,_⟩ := s.1.1.2 _ jd
  have al := (pair_mem_prod.mp (s.1.1.1 ja)).2
  obtain ⟨k,kd,b,bl,kb,ab⟩ := s.1.2.2 _ al
  refine ⟨k,kd,?_⟩
  rcases h.cf.1.2.2 _ jd _ kd with l|l|l
  · exact l
  · subst k
    have eq := (s.1.1.2 _ jd).unique ja kb
    subst b
    exact (mem_asymm ab ab).elim
  obtain ⟨x,xa,_,_,u,_⟩ := (s.2 _ jd _ al ja).1 _ l _ bl kb
  exact (mem_asymm ab ((h.singular.1.1.1.sub al).1 _ xa _ u.1)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
