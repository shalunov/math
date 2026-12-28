import IU1712Witnesses
/-! Data needed at just two source budgets. Each membership obligation is for a specified trace, refinement, split or decision set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a : ZFSet.{u}} {m : Arrow}
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {l : Levels r}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "Big" => ord (Cardinal.ord (succ r))
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing

variable (b : GroundZF S.M) (g : Generic S.forcing G)

/-- The one-host plan exists by plan_exists. Only its code and the
codes for the responses to named guests are used. -/
def SingleCodes (l : Levels r) (m : Arrow) : Prop :=
  ∃ w : Plan P l m (1 : Cardinal.{u}).ord.ToType,
    (∀ i, traceSet g r (w.hosts i).bit ∈ Ext ∧ PortCodes g (w.hosts i)) ∧
    ∀ D : Raw, Legal m Ext omega Base Base (D.get G) →
      ∃ (A : Matrix) (a : Accepted l m A), Trace g r A.bit (D.get G) ∧
        S.groundSet (Set.range fun p => (w.move A a p).q) ∈ S.M ∧
        ∀ p, S.iso (w.move A a p).q ∈ G → Readable g (w.move A a p).valid

theorem cheap (r : Cardinal.{u}) : ¬ price (succ r) .valency ≤ #r.ord.ToType :=
  fun e => (lt_succ r).not_ge (e.trans_eq (mk_ord_toType r))

/-- The obstruction book exists by book_exists. Collect is derived,
and there is no request for an obstruction at any smaller budget. -/
def StopCodes (l : Levels r) : Prop :=
  ∃ w : Book P l .valency (succ r) r.ord.ToType,
    ∀ F : Raw, Code.Family .valency Ext omega Base Base (F.get G) →
      ∃ (H : r.ord.ToType → Matrix) (a : ∀ j, Accepted l .valency (H j)),
        Lists g (ordSlots r.ord) (F.get G) H ∧
        let o := w.down (cheap r) H a
        S.groundSet (Set.range fun p => (o p).q) ∈ S.M ∧
        ∀ p, S.iso (o p).q ∈ G →
          let X := (o p).guest
          traceSet g r X.bit ∈ Ext ∧ PortCodes g X ∧ ∀ i, Supported S l .valency X (H i)

include b in
theorem single (ho : omega ∈ Ext) (hl : Base ∈ S.M) (ht : (ord (1 : Cardinal.{u}).ord) ∈ Ext)
    (codes : SingleCodes g l m) : Code.RosterCovers m Ext omega Base (ord (1 : Cardinal.{u}).ord) := by
  obtain ⟨w,inside,ok⟩ := codes
  have fr := finiteFrame b.basic g ho
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  have : Subsingleton (1 : Cardinal.{u}).ord.ToType := le_one_iff_subsingleton.mp (mk_ord_toType _).le
  have : Finite (1 : Cardinal.{u}).ord.ToType := Finite.of_injective (fun _ => (0 : Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _)
  apply upper g fr hL (s := ordSlots (1 : Cardinal.{u}).ord) (w := w)
  refine ⟨finite_range_mem fr _ (fun i => fr.pairs (fr.down ht (listed _ i)) (inside i).1),?_,?_⟩
  · exact fun i => ⟨(inside i).1,traceLegal g fr hL (w.typed i) (inside i).2⟩
  · intro D hd d
    obtain ⟨z,rfl⟩ := code_exists hd
    exact ok z d

include b in
theorem stop (ac : OrdinalChoice S.M) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (codes : StopCodes g l) : ¬ Code.RosterCovers .valency Ext omega Base Base := by
  obtain ⟨w,k⟩ := codes
  have fr := finiteFrame b.basic g ho
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  apply lower g b.basic ho hl (s := ordSlots r.ord) (w := w) (cheap := cheap r)
  refine ⟨genericCollect b g ac hl,?_⟩
  intro F hf f
  obtain ⟨z,rfl⟩ := code_exists hf
  obtain ⟨H,a,t,c,j⟩ := k z f
  refine ⟨H,a,t,c,?_⟩
  intro p hp
  obtain ⟨hx,ports,s⟩ := j p hp
  exact ⟨hx,traceLegal g fr hL (w.down (cheap r) H a p).typed ports,s⟩

/-- Only the exceptional value requires successor arithmetic. -/
def Arithmetic (U : ZFSet.{u}) (r : Cardinal.{u}) : Prop :=
  Cardinals U ∧ ord (succ r).ord ∈ U ∧ Next U (ord r.ord) (ord (succ r).ord) ∧
    Below U (prod (ord r.ord) (ord r.ord)) (ord r.ord) ∧ PowerSize U (ord r.ord) (ord (succ r).ord)

def Data (l : Levels r) (m : Arrow) (v : Cardinal.{u}) : Prop :=
  (price v m = 1 ∧ SingleCodes g l m) ∨
    (m = .valency ∧ v = succ r ∧ Arithmetic Ext r ∧ StopCodes g l)

theorem oneIn (hr : 1 < r) (hl : Base ∈ S.M) : (ord (1 : Cardinal.{u}).ord) ∈ S.M :=
  S.down hl (ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt (ord_lt_ord.mpr hr)))

structure Spectrum (U : ZFSet.{u}) (r v : Cardinal.{u}) (m : Arrow) : Prop where
  inside : ord (price v m).ord ∈ U
  comparison : ∀ I ∈ U, Code.RosterCovers m U omega (ord r.ord) I ↔ Below U (ord (price v m).ord) I
  labels : ∀ I ∈ U, ∀ {J : Type u}, Slots J I → (Below U (ord (price v m).ord) I ↔ price v m ≤ #J)

include b in
theorem spectrum (hr : 1 < r) (ac : OrdinalChoice S.M) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (data : Data g l m v) : Spectrum Ext r v m := by
  have fr := finiteFrame b.basic g ho
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  have U := generic_space b g
  rcases data with ⟨one,h⟩|⟨rfl,rfl,⟨cards,ht,next,square,sch⟩,c⟩
  · have ht := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
      (oneIn (S := S) hr hl)
    constructor <;> rw [one]
    · exact ht
    · exact fun _ hi => cutSpectrum U fr hL ht (single b g ho hl ht h) (.inl oneOrd) hi
    · exact fun _ hi _ s => weightOne fr hi ht s
  · exact ⟨ht,fun _ hi => cutSpectrum U fr hL ht (schUpper U fr .valency hL ht square sch)
      (.inr ⟨cards,next,stop b g ac ho hl c⟩) hi,fun _ hi _ s => weightNext U cards hi ht next s⟩

end IU1712.Join
end
