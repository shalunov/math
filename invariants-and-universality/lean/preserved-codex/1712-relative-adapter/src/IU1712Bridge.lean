import IU1712Input
/-! Bidirectional adapter. Resources are stated for particular Boolean
choices and actual internally coded sets. They neither assert reception
nor postulate any implication between a Boolean cover and a formula. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G

variable (hG : Generic S.forcing G) {J : Type u} {K : ZFSet.{u}}

/-- The host family as a single internal set, the small-port codes for
its entries, and the specific sets used by the chosen responses. -/
def OutputCodes (s : Slots J K) (w : Plan P l m J) : Prop :=
  packHosts s (fun i => traceSet hG r (w.hosts i).bit) ∈ N ∧
  (∀ i, PortCodes hG (w.hosts i)) ∧
  ∀ D ∈ N, Legal m N omega L L D → ∃ (A : Mtx) (a : Accepted l m A),
    Trace hG r A.bit D ∧
    S.groundSet (Set.range fun p => (w.move A a p).q) ∈ S.M ∧
    ∀ p, S.iso (w.move A a p).q ∈ G → Readable hG (w.move A a p).valid

/-- Here F varies over actual elements of N. The listing itself exists
by unpack and presentAll. Its compatibility with ground membership of
the indicated refinement and decision sets is an additional condition. -/
def InputCodes (s : Slots J K) (w : Book P l m v J) (cheap : ¬ price v m ≤ #J) : Prop :=
  Collect N L ∧
  ∀ F ∈ N, Family m N omega L K F →
    ∃ (H : J → Mtx) (a : ∀ j, Accepted l m (H j)), Lists hG s F H ∧
      let b := w.down cheap H a
      S.groundSet (Set.range fun p => (b p).q) ∈ S.M ∧
      ∀ p, S.iso (b p).q ∈ G →
        let X := (b p).guest
        traceSet hG r X.bit ∈ N ∧ PortCodes hG X ∧ ∀ i, Supported S l m X (H i)

def Resources (l : Levels r) (m : Arrow) (v : Cardinal.{u}) (s : Slots J K) : Prop :=
  ∃ w : Book P l m v J, (∀ b, OutputCodes hG s (w.up b)) ∧
    ∀ cheap, InputCodes hG s w cheap

theorem entry_mem (fr : Frame N) {Y : J → ZFSet.{u}} {s : Slots J K}
    (inside : packHosts s Y ∈ N) (j : J) : Y j ∈ N := by
  have e := fr.down inside (ZFSet.mem_range_self (f := fun i => ZFSet.pair (s.key i) (Y i)) j)
  have t : ({s.key j,Y j} : ZFSet) ∈ N := fr.down e (mem_pair.mpr (.inr rfl))
  exact fr.down t (mem_pair.mpr (.inr rfl))

theorem listings (fr : FiniteFrame N) (hr : 0 < r) (hl : L ∈ N) (s : Slots J K)
    (l : Levels r) (m : Arrow) :
    ∀ F ∈ N, Family m N omega L K F →
      ∃ H : J → Mtx, (∀ j, Accepted l m (H j)) ∧ Lists hG s F H :=
  fun _ _ fam => unpack hG fr hr s (presentAll hG fr hl l m) fam

theorem budget (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    {s : Slots J K} (data : Resources hG l m v s) :
    RosterCovers m N omega L K ↔ price v m ≤ #J := by
  obtain ⟨w,up,down⟩ := data
  have fr := finiteFrame hM hG ho
  have hL := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
  constructor
  · intro cover
    by_contra cheap
    refine lower hG hM ho hl (s := s) (w := w) (cheap := cheap) ?_ cover
    refine ⟨(down cheap).1,?_⟩
    intro F hf fam
    obtain ⟨H,a,k,c,b⟩ := (down cheap).2 F hf fam
    refine ⟨H,a,k,c,?_⟩
    intro p hp
    obtain ⟨hx,ports,tests⟩ := b p hp
    exact ⟨hx,traceLegal hG fr hL (w.down cheap H a p).typed ports,tests⟩
  · intro b
    obtain ⟨inside,ports,guests⟩ := up b
    exact upper hG fr hL (s := s) (w := w.up b)
      ⟨inside,fun j => ⟨entry_mem fr.toFrame inside j,
        traceLegal hG fr hL ((w.up b).typed j) (ports j)⟩,guests⟩

theorem at_iff_internal (side : Side P r v) (hM : ModelsGround S.M)
    (ho : omega ∈ N) (hl : L ∈ S.M) {s : Slots J K}
    (data : Resources hG l m v s) {a : B} (ha : a ≠ ⊥) :
    At l a m J ↔ RosterCovers m N omega L K :=
  (side.budgets l a ha m J).trans (budget hG hM ho hl data).symm

theorem at_iff_formula (side : Side P r v) (hM : ModelsGround S.M)
    {o y j : Stage.Domain hG} (ho : Stage.read hG o = omega) (hy : Stage.read hG y = L)
    (hj : Stage.read hG j = K) (hl : L ∈ S.M) {s : Slots J K}
    (data : Resources hG l m v s) {a : B} (ha : a ≠ ⊥) :
    At l a m J ↔ Stage.sat hG [o,y,j] (Lang.sentence m) := by
  have e := Stage.read_in hG o
  rw [ho] at e
  rw [Lang.atNames hM hG,ho,hy,hj]
  exact at_iff_internal hG side hM e hl data ha

open EastonBV.Name

theorem readOrdinal (side : Side P r v) (hM : ModelsGround S.M) {a : Ordinal.{u}}
    {x : Name B} (hx : Stage.Represents hG x (ord a)) (ha : ord a ∈ S.M)
    (l : Levels r) (m : Arrow) :
    (S.generic hG).point.sees (ordinalBudget l m x) ↔ price v m ≤ #a.ToType := by
  have he := (Stage.rep_eq hM hG hx (Stage.rep_check hM hG (ordPreset a) ha)).mp rfl
  rw [side.read, mk_toType,← ord_le]
  let k : Name B := check (ordPreset (price v m).ord)
  let t : Name B := check (ordPreset a)
  constructor
  · intro e
    by_contra! small
    have yes : mem t k = ⊤ := (check_mem_exact _ _).trans
      (ite_eq_left (ordPreset_mem_of_lt small))
    have h := mem_congr_item t x k
    rw [beq_symm t x,yes,inf_top_eq] at h
    exact (S.generic hG).point.proper ((S.generic hG).point.up inf_compl_eq_bot.le ((S.generic hG).point.meet ((S.generic hG).point.up h he) ((S.generic hG).point.up inf_le_right e)))
  · intro big
    have no : mem t k = ⊥ := (check_mem_exact _ _).trans
      (ite_eq_right (fun h => big.not_gt (ordPreset_mem_exact.mp h)))
    have avoid : beq x t ≤ (mem x k)ᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
        (bot_unique ((mem_congr_item x t k).trans_eq no)))
    exact (S.generic hG).point.meet ((S.generic hG).point.up (le_iSup (fun b => beq x (check (ordPreset b))) a) he)
      ((S.generic hG).point.up avoid he)

theorem ordinal_adapter (side : Side P r v) (hM : ModelsGround S.M) {a : Ordinal.{u}}
    {x : Name B} (hx : Stage.Represents hG x (ord a)) (ha : ord a ∈ S.M)
    (ho : omega ∈ N) (hl : L ∈ S.M) (data : Resources hG l m v (ordSlots a)) :
    (S.generic hG).point.sees (ordinalBudget l m x) ↔ SubCovers m N omega L (ord a) := by
  have hL := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
  rw [padding (finiteFrame hM hG ho) hL]
  exact (readOrdinal hG side hM hx ha l m).trans (budget hG hM ho hl data).symm

end IU1712.Code
end
