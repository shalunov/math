import IU1712Refinements
/-! Incidence at actual conditions, evaluation and finite first-order separation of the split sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

def duo (s : Slots I X) (t : Slots J Y) : Slots (I × J) (prod X Y) where
  key z := pair (s.key z.1) (t.key z.2)
  inj := by
    intro i j e
    obtain ⟨x,y⟩ := pair_inj.mp e
    exact Prod.ext (s.inj x) (t.inj y)
  mem z := pair_mem_prod.mpr ⟨s.mem z.1,t.mem z.2⟩
  onto := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    obtain ⟨i,rfl⟩ := s.onto _ hx
    obtain ⟨j,rfl⟩ := t.onto _ hy
    exact ⟨(i,j),rfl⟩

/-- The Boolean coefficients are represented by their condition sections. -/
def Incidence (S : Stage P) (s : Slots I X) (a : I → Alg) : Prop :=
  ∃ D ∈ S.M, ∀ i p, pair (s.key i) (S.code.tag p) ∈ D ↔ condition p ≤ a i

variable {s : Slots I X} {t : Slots J Y} {a c : I → PosetRO P}

include b g in
theorem readIncidence (hx : X ∈ S.M) (h : Incidence S s a) :
    ∃ D ∈ Ext, D ⊆ X ∧ ∀ i, s.key i ∈ D ↔ (S.generic g).point.sees (a i) := by
  obtain ⟨R,hr,rw'⟩ := h
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  obtain ⟨D,hd,d,r⟩ := reader_exists (generic_space b g) (inc hx)
    (filterSet_mem_extension S.forcing (b.basic.checkFragment S.forcing) g) (inc hr)
  refine ⟨D,hd,d,?_⟩
  intro i
  rw [r _ (s.mem i)]
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨⟨w,hw⟩,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨p,rfl⟩ := S.iso.surjective w
    exact ⟨p,hw,(rw' i p).mp k⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,(mem_filterSet S.forcing G (S.iso p)).mpr hp,(rw' _ _).mpr e⟩

theorem avoid {p : P} {v : Alg} :
    condition p ≤ vᶜ ↔ ∀ q ≤ p, ¬ condition q ≤ v := by
  constructor
  · intro e q h h'
    exact IU1637.condition_nonzero q (bot_unique ((le_inf h' ((condition_mono h).trans e)).trans
      inf_compl_eq_bot.le))
  · intro h
    apply (condition_le_iff _ _).mpr
    exact (lower_mem_hnot _ _).mpr fun q hq e => h q hq ((condition_le_iff _ _).mpr e)

theorem avoidJoin {p : P} : condition p ≤ (⨆ i, a i)ᶜ ↔
    ∀ q ≤ p, ∀ i, ¬ condition q ≤ a i := by
  rw [avoid]
  exact ⟨fun h q hq i e => h _ hq (e.trans (le_iSup a i)),by
    intro h q hq e
    obtain ⟨w,hw,i,j⟩ := condition_choose e
    exact h _ (hw.trans hq) i j⟩

include b in
theorem denseCode {D : Set P} {A : ZFSet.{u}} (ha : A ∈ S.M) (h : ∀ p, pt p ∈ A ↔ p ∈ D) :
    S.groundSet {p | (∀ q ≤ p, q ∉ D) ∨ p ∈ D} ∈ S.M := by
  have U := ground_space S.forcing b
  have hv := (two ha S.order_mem).cons S.carrier_mem
  obtain ⟨T,ht,t⟩ := select U S.carrier_mem hv
    ((Test.every U (parameter hv 0)
      ((Test.edge U Slot.new input.up (parameter hv 2).up).imp
        (Test.mem Slot.new (parameter hv 1).up).not)).or (Test.mem input (parameter hv 1)))
  suffices S.groundSet {p | (∀ q ≤ p, q ∉ D) ∨ p ∈ D} = T by rwa [this]
  apply groundEq (fun _ hz => ((t _).mp hz).1)
  intro p
  rw [t,and_iff_right (S.code.tag_mem p)]
  apply or_congr _ (h p)
  constructor
  · exact fun f q hq e => f _ (S.code.tag_mem q) ((S.code.pair_iff _ _).mpr hq) ((h q).mpr e)
  · intro f z hz zp ez
    obtain ⟨q,rfl⟩ := (indices S).onto _ hz
    exact f q ((S.code.pair_iff _ _).mp zp) ((h q).mp ez)

include b in
theorem incSplit (hx : X ∈ S.M) (h : Incidence S s a) : Split S a := by
  obtain ⟨R,hr,r⟩ := h
  let D : Set P := {p | ∃ i, condition p ≤ a i}
  have U := ground_space S.forcing b
  have hv := two hx hr
  obtain ⟨T,ht,t⟩ := select U S.carrier_mem hv
    (Test.someIn U (parameter hv 0) (Test.edge U Slot.new input.up (parameter hv 1).up))
  have k (p : P) : pt p ∈ T ↔ p ∈ D := by
    rw [t,and_iff_right (S.code.tag_mem p)]
    constructor
    · rintro ⟨x,xh,e⟩
      obtain ⟨i,rfl⟩ := s.onto _ xh
      exact ⟨_,(r i p).mp e⟩
    · rintro ⟨i,e⟩
      exact ⟨_,s.mem i,(r _ _).mpr e⟩
  have eq : splitSet a = {p | (∀ q ≤ p, q ∉ D) ∨ p ∈ D} := by
    ext p
    exact or_congr (avoidJoin.trans
      ⟨by rintro h q hq ⟨i,e⟩; exact h q hq i e,fun h q hq i e => h q hq ⟨i,e⟩⟩) Iff.rfl
  unfold Split
  rw [eq]
  exact denseCode b ht k

include b in
theorem incMeet (hx : X ∈ S.M) (h : Incidence S s a) (k : Incidence S s c) :
    Incidence S s (fun i => a i ⊓ c i) := by
  obtain ⟨D,hd,d⟩ := h
  obtain ⟨E,he,e⟩ := k
  have hv := two hd he
  obtain ⟨R,hr,_,r⟩ := cutPairs (ground_space S.forcing b) hx S.carrier_mem hv
    (d := fun x p => pair x p ∈ D ∧ pair x p ∈ E)
    ((Test.edge (ground_space S.forcing b) Slot.new.up Slot.new (parameter hv 0).up.up).and
      (Test.edge (ground_space S.forcing b) Slot.new.up Slot.new (parameter hv 1).up.up))
  refine ⟨R,hr,fun i p => ?_⟩
  rw [r,and_iff_right (s.mem i),and_iff_right (S.code.tag_mem p),d,e,le_inf_iff]

end IU1712.Stock
end
