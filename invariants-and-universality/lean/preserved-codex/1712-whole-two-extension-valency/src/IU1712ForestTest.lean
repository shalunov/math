import IU1712NormalLists
/-! The pure finite leaf test and its simultaneous decision for an actual internal forest. -/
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

variable {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {D E N : ZFSet.{u}}

include b in
theorem groundFrame : FiniteFrame S.M := by
  have U := ground_space S.forcing b
  have args : Params S.M (fun _ => pc) := fun _ => S.carrier_mem
  obtain ⟨T,ht,t⟩ := select U S.carrier_mem args (Test.eq input input).not
  have he : T = ∅ := ZFSet.ext fun z => iff_of_false
    (fun a => ((t z).mp a).2 rfl) (notMem_empty z)
  refine ⟨⟨fun h => U.down h,fun h k => U.pairing h k⟩,he ▸ ht,?_⟩
  intro x y hx hy
  rw [ZFSet.insert_eq]
  have B := (b.basic.checkFragment S.forcing).toGroundBase
  exact B.union (B.singleton hx) hy

def Safe (N L D p : ZFSet.{u}) : Prop :=
  ∀ E ∈ N, (∀ x ∈ L, ∀ y ∈ L, pair x y ∈ E ↔ Cell N D x y p) → Relative.Acyclic N L E

def safeTest {Y : Type (u+1)} {c : Env N Y} (U : Space N) {l d p : Y → ZFSet.{u}}
    (hl : Slot c l) (hd : Slot c d) (hp : Slot c p) :
    Test c (fun w => Safe N (l w) (d w) (p w)) :=
  Test.all ((Test.every U hl.up (Test.every U hl.up.up
    ((Test.edge U Slot.new.up Slot.new Slot.new.up.up).iff
      (cellTest U hd.up.up.up Slot.new.up Slot.new hp.up.up.up)))).imp
        (Test.Acyclic U hl.up Slot.new))

include b in
theorem forestPoint (ho : omega ∈ Ext) (hl : Base ∈ S.M) (h : Leaves Ext omega Base E)
    (t : Trace g r A.bit E) (hd : D ∈ S.M)
    (d : ∀ x y p, Cell S.M D (lab x) (lab y) (pt p) ↔ condition p ≤ A.bit x y) :
    ∃ p, S.iso p ∈ G ∧ ∀ q ≤ p, Safe S.M Base D (pt q) := by
  have U := ground_space S.forcing b
  have v := two hl hd
  obtain ⟨W,hw,u⟩ := select U S.carrier_mem v
    (safeTest U (parameter v 0) (parameter v 1) input).not
  let bad := {p : P | ¬ Safe S.M Base D (pt p)}
  have c := denseCode b (D := bad) hw (fun p => (u _).trans (and_iff_right (S.code.tag_mem p)))
  have dense (p : P) : ∃ q ≤ p, (∀ a ≤ q, a ∉ bad) ∨ q ∈ bad := by
    by_cases z : ∃ q ≤ p, q ∈ bad
    · obtain ⟨q,e,f⟩ := z
      exact ⟨_,e,.inr f⟩
    exact ⟨p,le_rfl,.inl fun q e f => z ⟨_,e,f⟩⟩
  obtain ⟨p,hp,j|k⟩ := Stage.meets g _ c dense
  · exact ⟨p,hp,fun q e => not_not.mp (j q e)⟩
  exfalso
  apply k
  intro Z _ a T ht sub ne small
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  obtain ⟨n,hn,fin,F,hf,f⟩ := small
  obtain ⟨x,hx,leaf⟩ := (leafTest (finiteFrame b.basic g ho)).mp h _ (inc ht) sub ne
    ⟨n,inc hn,fin,F,inc hf,f⟩
  have imp (x y : ZFSet.{u}) (hx : x ∈ T) (hy : y ∈ T) (xy : pair x y ∈ Z) :
      pair x y ∈ E := by
    obtain ⟨i,rfl⟩ := (ordSlots _).onto _ (sub _ hx)
    obtain ⟨j,rfl⟩ := (ordSlots _).onto _ (sub _ hy)
    exact (t _ _).mpr ⟨_,hp,(d _ _ p).mp ((a _ (sub _ hx) _ (sub _ hy)).mp xy)⟩
  exact ⟨_,hx,fun _ hy _ hz xy xz => leaf _ hy _ hz (imp _ _ hx hy xy) (imp _ _ hx hz xz)⟩

theorem decideFinite (T : Finset I) (f : I → Alg) (p : P) :
    ∃ q ≤ p, ∀ i ∈ T, condition q ≤ f i ∨ condition q ≤ (f i)ᶜ := by
  induction T using Finset.induction_on generalizing p with
  | empty => exact ⟨_,le_rfl,fun i h => (Finset.notMem_empty _ h).elim⟩
  | @insert i t _ ih =>
    obtain ⟨q,a,h⟩ := ih p
    by_cases e : ∃ w ≤ q, condition w ≤ f i
    · obtain ⟨w,k,l⟩ := e
      refine ⟨_,k.trans a,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|j'
      · exact .inl l
      · exact (h j j').imp (condition_mono k).trans (condition_mono k).trans
    refine ⟨_,a,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|j'
    · exact .inr (avoid.mpr fun w k l => e ⟨w,k,l⟩)
    · exact h j j'

end IU1712.Stock
end
