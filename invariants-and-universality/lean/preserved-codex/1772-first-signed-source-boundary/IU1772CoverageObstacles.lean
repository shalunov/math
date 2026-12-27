import IU1772CoverageTargets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Exact consequences of a missing source. All targets can be covered
even on infinite old supports, leaving only guest decisions and traces. -/
def RisingTraces (M N n t H x : ZFSet.{u}) :=
  ∃ z : ZFSet.{u} → ZFSet.{u}, ∀ i ∈ n,
    z i ∈ t ∧ x ∈ z i ∧ (∃ j ∈ t, Index M n t x j ∧ TraceAt N t H j (z i)) ∧
    ∀ k ∈ i, z k ∈ z i

def NarrowTraces (M N n t H x : ZFSet.{u}) :=
  ∃ a ∈ M, a ⊆ t ∧ SmallIn M n a ∧ ∀ z ∈ t, x ∈ z → ∀ j ∈ t, Index M n t x j →
    TraceAt N t H j z → z ∈ a

theorem exclude_rising {N : ZFSet.{u}} (W : Space M) (hn : n ∈ M)
    (init : Initial M n) (ot : OrdinalSet t) (short : NarrowTraces M N n t H x) :
    ¬ RisingTraces M N n t H x := by
  obtain ⟨a,ha,sub,sm,all⟩ := short
  rintro ⟨z,r⟩
  refine small_excludes_increasing W hn ha init ot sub sm z ?_ (fun i hi => (r i hi).2.2.2)
  intro i hi
  obtain ⟨zt,lt,⟨j,jt,idx,tr⟩,_⟩ := r i hi
  exact all _ zt lt _ jt idx tr

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

def SignFailure (V : ZFSet.{u}) (G : Set (A₀).Conditions) (x K : ZFSet.{u}) :=
  ∃ g ∈ support M n t ∅, ¬ Set.Finite {a : ZFSet.{u} | a ∈ g} ∧ ∃ v ∈ G,
    Legal C₀ O₀ M (lifted W P Q₀ n t V) (request M t C₀ K) H₀ t ∅ v.val g ∧ ¬ Uses t ∅ x g ∧
    ∀ u : (A₀).Conditions, (A₀).le u v →
      ∃ y ∈ t, ∃ w ∈ t, pair ∅ (image y w) ∈ g ∧
        ¬ Decided C₀ O₀ (request M t C₀ K) (pair x y) u.val

theorem settlement_failure {G : Set (A₀).Conditions}
    (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
    (bad : SettlementFailure W P hn ht hy V G x K) :
    SignFailure W P hn ht hy V G x K := by
  obtain ⟨g,sg,v,hv,leg,miss,fail⟩ := bad
  refine ⟨g,sg,?_,v,hv,leg,miss,?_⟩
  · intro fin
    obtain ⟨s,l,w⟩ := finite_settle W P hn ht hy hd dn hi reg v x K fin
    exact fail s l w
  · intro u l
    by_contra! h
    have dec : Decides C₀ O₀ F₀ t ∅ x u.val g := h
    obtain ⟨s,k,r⟩ := settle_decided W P hn ht hy reg sg u (Legal.lower l leg) dec
    exact fail s ((A₀).trans k l) r

theorem nonempty_guest {G : Set (A₀).Conditions} (hx : x ∈ t)
    (bad : SignFailure W P hn ht hy V G x K) : K ≠ ∅ := by
  obtain ⟨g,_,_,v,_,_,_,fail⟩ := bad
  obtain ⟨y,yt,_,_,_,und⟩ := fail v ((A₀).refl v)
  intro e
  apply und
  by_cases eq : x = y
  · exact .inl ⟨_,v.property,(A₀).refl v,(guest_bit W ht hx yt v.property).mpr (.inl eq)⟩
  right
  rintro u _ _ ⟨q,hq,_,bit⟩
  rcases (guest_bit W ht hx yt hq).mp bit with l|l|l
  · exact eq l
  · exact notMem_empty _ (e ▸ (zero_iff (pair_mem_prod.mpr ⟨hx,yt⟩) hq).mp l.2)
  exact notMem_empty _ (e ▸ (zero_iff (pair_mem_prod.mpr ⟨yt,hx⟩) hq).mp l.2)

end MixedBV.Ground.Relative.Native.Signed
end
