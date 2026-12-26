import IU1712Trace
/-! From a Boolean map to a coded induced map at the represented filter.
All joins used to read rows are tied to particular ground sets. -/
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

variable (hG : Generic S.forcing G)
variable {A H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)} {a : PosetRO P}
  {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P} {D T : ZFSet.{u}}

def reverseRow (h : (mode l m).sends (P := P) a A H f) (hv : (mode l m).val) (x y : V) :=
  (h.2.reverse hv x y).choose

structure Readable (h : (mode l m).sends (P := P) a A H f) : Prop where
  graph : traceSet hG r f ∈ N
  rows : ∀ x, Split S (f x)
  back : ∀ (hv : (mode l m).val) (x y : V), traceSet hG r (reverseRow h hv x y) ∈ N
  neighbors : ∀ (hv : (mode l m).val) (x y w : V),
    Split S (fun z => reverseRow h hv x y w z ⊓ A.bit x z)
  paths : (mode l m).iso → Paths S A ∧ Paths S H

theorem readBack (d : Trace hG r A.bit D) (t : Trace hG r H.bit T)
    (h : (mode l m).sends (P := P) a A H f) (s : Readable hG h)
    (hv : (mode l m).val) (x y : V) (ha : (S.generic hG).point.sees (a ⊓ f x y)) :
    Back N L D (tag x) L T (tag y) := by
  obtain ⟨total,inj,one⟩ := (h.2.reverse hv x y).choose_spec
  refine ⟨_,s.back hv x y,traceSet_match hG ha one inj,?_⟩
  intro w hw edge
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hw
  obtain ⟨z,hz⟩ := pick hG (s.neighbors hv x y i)
    ((S.generic hG).point.up (total i) ((S.generic hG).point.meet ha ((t y i).mp edge)))
  exact ⟨_,listed _ z,(d x z).mpr ((S.generic hG).point.up inf_le_right hz),
    (traceSet_trace hG _ i z).mpr ((S.generic hG).point.up inf_le_left hz)⟩

theorem seen_congr {a b c : B} (ha : (S.generic hG).point.sees a) (e : a ⊓ b = a ⊓ c) :
    (S.generic hG).point.sees b ↔ (S.generic hG).point.sees c := by
  constructor
  · exact fun h => (S.generic hG).point.up (e.le.trans inf_le_right) ((S.generic hG).point.meet ha h)
  · exact fun h => (S.generic hG).point.up (e.ge.trans inf_le_right) ((S.generic hG).point.meet ha h)

theorem readIso (B₀ : FiniteFrame N) (hl : L ∈ N)
    (da : Shape L D) (th : Shape L T) (d : Trace hG r A.bit D) (t : Trace hG r H.bit T)
    (h : (mode l m).sends (P := P) a A H f) (s : Readable hG h)
    (iso : (mode l m).iso) (x z y w : V) (ha : (S.generic hG).point.sees (a ⊓ f x y ⊓ f z w)) :
    ∀ n ∈ omega, Steps N D n (tag x) (tag z) ↔ Steps N T n (tag y) (tag w) := by
  intro n hn
  obtain ⟨k,rfl⟩ := omega_cases hn
  cases k with
  | zero =>
    have no (U i j : ZFSet.{u}) : ¬ Steps N U (von 0) i j := by
      rintro ⟨_,_,⟨a,ha,_⟩,_⟩
      exact notMem_empty a ha
    exact iff_of_false (no _ _ _) (no _ _ _)
  | succ k =>
    have inN (i : V) := B₀.down hl (listed _ i)
    rw [steps_iff B₀ (inN x) (inN z), steps_iff B₀ (inN y) (inN w),
      ← readPaths hG B₀ hl da d (s.paths iso).1,
      ← readPaths hG B₀ hl th t (s.paths iso).2]
    rw [inf_assoc,inf_comm (f x y),← inf_assoc] at ha
    exact seen_congr hG ha (h.2.paths iso z x w y k)

theorem readMap (B₀ : FiniteFrame N) (hl : L ∈ N)
    (da : Shape L D) (th : Shape L T) (d : Trace hG r A.bit D) (t : Trace hG r H.bit T)
    (h : (mode l m).sends (P := P) a A H f) (s : Readable hG h) (ha : (S.generic hG).point.sees a) :
    MapTest m N omega L D L T (traceSet hG r f) := by
  refine ⟨traceSet_match hG ha h.2.unique h.2.inj,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := (Stage.ordinal_elements _ _).mp hi
    obtain ⟨y,hy⟩ := pick hG (s.rows x) ((S.generic hG).point.up (h.1 x) ha)
    exact ⟨_,listed _ y,(traceSet_trace hG _ x y).mpr hy⟩
  intro i hi j hj ij
  obtain ⟨x,rfl⟩ := (Stage.ordinal_elements _ _).mp hi
  obtain ⟨y,rfl⟩ := (Stage.ordinal_elements _ _).mp hj
  have xy := (S.generic hG).point.meet ha ((traceSet_trace hG _ x y).mp ij)
  constructor
  · have k := readBack hG d t h s
    cases m
    · rfl
    · exact k trivial x y xy
    · exact k trivial x y xy
  intro u hu v hv uv
  obtain ⟨z,rfl⟩ := (Stage.ordinal_elements _ _).mp hu
  obtain ⟨w,rfl⟩ := (Stage.ordinal_elements _ _).mp hv
  have b := (S.generic hG).point.meet xy ((traceSet_trace hG _ z w).mp uv)
  refine ⟨(d x z).trans ((seen_congr hG b (h.2.signs x z y w)).trans (t y w).symm),?_⟩
  have k := readIso hG B₀ hl da th d t h s
  cases m
  · rfl
  · rfl
  · exact k trivial x z y w b

end IU1712.Code
end
