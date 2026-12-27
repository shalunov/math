import IU11122RetainedBitGraph

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {k j x b μ S β γ z C I C₀ f h bits T t m r i : V.obj}

/-- A bit preimage is separated within C₀ itself. This includes tests
outside omega, whose preimages are empty. -/
theorem retained_bit_event (hs : ∀ t, V.mem t S ↔ SignedCut V t)
    (rb : Rays V S β) (cs : V.sub C₀ S) (small : V.AtMost C₀ V.omega)
    (words : ∀ t, V.mem t S → RetainedWord V C₀ h bits V.one V.omega t (V.app T t))
    (m : V.obj) :
    ∃ B, V.sub B C₀ ∧ V.AtMost B V.omega ∧ V.mem B β ∧
      ∀ t, V.mem t B ↔ V.mem t S ∧ V.mem m (V.app T t) := by
  obtain ⟨B,test⟩ := V.cut C₀
    (push C₀ (push h (push bits (push V.one (push m (V.env V.omega))))))
    (fun s => V.mem (s 5) (s 6) ∧ RetainedBit V (s 1) (s 2) (s 3) (s 4) (s 0) (s 5))
    (by unfold RetainedBit; int16410)
  change ∀ t, V.mem t B ↔ V.mem t C₀ ∧ V.mem m V.omega ∧ RetainedBit V C₀ h bits V.one t m at test
  have sub : V.sub B C₀ := fun _ u => ((test _).mp u).1
  have bound := ZFCModel.trans (sub_bound sub) small
  refine ⟨B,sub,bound,countable_signed_event hs rb (fun _ u => cs _ (sub _ u)) bound,?_⟩
  intro t
  rw [test]
  constructor
  · rintro ⟨mt,yes⟩
    exact ⟨cs _ mt,(words _ (cs _ mt) m).mpr yes⟩
  rintro ⟨mt,yes⟩
  have hit := (words _ mt m).mp yes
  exact ⟨hit.2.1,hit⟩

/-- The single total graph and its actual inverse bit events. -/
structure RetainedBitMap (V : ZFCModel.{0}) (S β γ C₀ h I j bits T : V.obj) : Prop where
  graph : V.Map T S (V.power V.omega)
  address : ∀ t, V.mem t C₀ → ∀ m, V.mem m V.omega →
    V.mem (V.app h t) I ∧ V.mem (V.ordered (V.app h t) m) j ∧
    V.mem (V.app bits (V.ordered (V.app h t) m)) V.two
  read : ∀ t, V.mem t S → ∀ m, V.mem m (V.app T t) ↔
    V.mem m V.omega ∧ V.mem t C₀ ∧ V.app bits (V.ordered (V.app h t) m) = V.one
  outside : ∀ t, V.mem t S → ¬ V.mem t C₀ → V.app T t = V.empty
  vacant : C₀ = V.empty → ∀ t, V.mem t S → V.app T t = V.empty
  event : ∀ m, ∃ B, V.sub B C₀ ∧ V.AtMost B V.omega ∧ V.mem B β ∧
    ∀ t, V.mem t B ↔ V.mem t S ∧ V.mem m (V.app T t)
  measurable : Meas V.toSets S β (V.power V.omega) γ T

theorem retained_bit_map (hs : ∀ t, V.mem t S ↔ SignedCut V t)
    (rb : Rays V S β) (rg : Rays V (V.power V.omega) γ)
    (cs : V.sub C₀ S) (small : V.AtMost C₀ V.omega)
    (prod : ProdSet V.toSets k V.omega j)
    (incl : V.sub I k) (inv : V.Map h C₀ I) (arr : V.Map bits j V.two) :
    ∃ T, RetainedBitMap V S β γ C₀ h I j bits T := by
  obtain ⟨T,mt,words⟩ := retained_word_graph V S C₀ h bits
  have outside (t) (st : V.mem t S) (no : ¬ V.mem t C₀) : V.app T t = V.empty := by
    apply empty_bound (V := V)
    intro m mm
    exact (no (((words _ st m).mp mm).2.1)).elim
  have ev := retained_bit_event hs rb cs small words
  refine ⟨T,mt,fun _ a _ b => retained_address prod incl inv arr a b,?_,outside,
    fun eq t st => outside t st (eq.symm ▸ V.laws.empty_spec t),ev,?_⟩
  · intro t st m
    exact (words t st m).trans (and_congr_right (fun mm => retained_bit_iff prod incl inv arr mm))
  apply ray_meas rb.1 rg mt
  intro m
  obtain ⟨B,_,_,mb,eq⟩ := ev m
  exact ⟨B,mb,fun t st => (eq t).trans (and_iff_right st)⟩

end
end IU11122
