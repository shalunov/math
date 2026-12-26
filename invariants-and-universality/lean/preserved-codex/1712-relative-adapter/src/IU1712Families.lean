import IU1712Plans
/-! Internal host functions on arbitrary subsets of a budget code.
Holes never create extra hosts. The reverse translation fills unused
slots on the Boolean side only. -/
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
  {J : Type u} {K F D T : ZFSet.{u}}

structure Slots (J : Type u) (K : ZFSet.{u}) where
  key : J → ZFSet.{u}
  inj : Function.Injective key
  mem : ∀ i, key i ∈ K
  onto : ∀ x ∈ K, ∃ j, key j = x

def ordSlots (a : Ordinal.{u}) : Slots a.ToType (ord a) where
  key := atOrd a
  inj := listed_inj a
  mem := listed a
  onto := by
    intro x hx
    obtain ⟨i,h⟩ := (Stage.ordinal_elements a x).mp hx
    exact ⟨i,h.symm⟩

def packHosts (s : Slots J K) (H : J → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i => ZFSet.pair (s.key i) (H i)

theorem packed {U O X : ZFSet.{u}} (s : Slots J K) (H : J → ZFSet.{u})
    (legal : ∀ j, H j ∈ U ∧ Legal m U O X X (H j)) :
    Family m U O X K (packHosts s H) := by
  constructor
  · intro e he
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨_,s.mem i,_,(legal i).1,rfl,(legal i).2⟩
  · intro j _ Y _ Z _ ey ez
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp ey
    obtain ⟨k,hk⟩ := ZFSet.mem_range.mp ez
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hi
    obtain ⟨e,rfl⟩ := ZFSet.pair_inj.mp hk
    exact congrArg H (s.inj e).symm

theorem family_entry {U O X : ZFSet.{u}} (fam : Family m U O X K F)
    {j : ZFSet.{u}} (e : ZFSet.pair j D ∈ F) : j ∈ K ∧ D ∈ U ∧ Legal m U O X X D := by
  obtain ⟨i,hi,Y,hy,p,t⟩ := fam.1 _ e
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp p
  exact ⟨hi,hy,t⟩

theorem emptyLegal {U O X : ZFSet.{u}} (m : Arrow)
    (he : (∅ : ZFSet) ∈ U) (hx : ∃ i, i ∈ X) : Legal m U O X X ∅ := by
  refine ⟨⟨fun _ h => (notMem_empty _ h).elim,fun _ _ _ _ h => (notMem_empty _ h).elim⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := hx
    exact fun _ _ => ⟨i,hi,_,he,fun _ _ _ _ _ _ _ _ h => (notMem_empty _ h).elim,
      fun _ _ h => (notMem_empty _ h).elim⟩
  · cases m with
    | ordinary | valency => rfl
    | forest =>
      change Leaves _ _ _ _
      rintro Y _ _ _ ⟨y,hy,_⟩
      exact ⟨y,hy,fun _ _ _ _ h => (notMem_empty _ h).elim⟩

/-- Pointwise production of Boolean graph names, separated from the
translation of maps and the quantifier over families. -/
def Present (l : Levels r) (m : Arrow) : Prop :=
  ∀ D ∈ N, Legal m N omega L L D → ∃ A : Mtx, Accepted l m A ∧ Trace hG r A.bit D

def Lists (s : Slots J K) (F : ZFSet.{u}) (H : J → Mtx) : Prop :=
  ∀ i Y, ZFSet.pair (s.key i) Y ∈ F → Trace hG r (H i).bit Y

theorem unpack (B₀ : FiniteFrame N) (hr : 0 < r) (s : Slots J K)
    (make : Present hG l m) (fam : Family m N omega L K F) :
    ∃ H : J → Mtx, (∀ j, Accepted l m (H j)) ∧ Lists hG s F H := by
  have someLabel : Nonempty V := mk_ne_zero_iff.mp ((mk_ord_toType r).trans_ne hr.ne')
  obtain ⟨A,a,_⟩ := make _ B₀.empty (emptyLegal m B₀.empty ⟨_,listed _ someLabel.some⟩)
  have step (i : J) : ∃ H : Mtx, Accepted l m H ∧
      ∀ Y, ZFSet.pair (s.key i) Y ∈ F → Trace hG r H.bit Y := by
    by_cases e : ∃ Y, ZFSet.pair (s.key i) Y ∈ F
    · obtain ⟨Y,hy⟩ := e
      obtain ⟨_,u,k⟩ := family_entry fam hy
      obtain ⟨H,b,t⟩ := make Y u k
      refine ⟨H,b,?_⟩
      intro Z hz
      obtain rfl := fam.2 _ (s.mem i) _ u _ (family_entry fam hz).2.1 hy hz
      exact t
    · exact ⟨A,a,fun Y h => (e ⟨Y,h⟩).elim⟩
  choose H b t using step
  exact ⟨H,b,t⟩

/-- Data to be supplied on the actual choices. The membership of the
dense refinement ranges, not a truth value at the filter, is required. -/
def UpperStock (s : Slots J K) (w : Plan P l m J) : Prop :=
  let Y := fun i => traceSet hG r (w.hosts i).bit
  packHosts s Y ∈ N ∧
  (∀ j, Y j ∈ N ∧ Legal m N omega L L (Y j)) ∧
  ∀ D ∈ N, Legal m N omega L L D → ∃ (A : Mtx) (a : Accepted l m A),
    Trace hG r A.bit D ∧
    S.groundSet (Set.range fun p => (w.move A a p).q) ∈ S.M ∧
    ∀ p, S.iso (w.move A a p).q ∈ G → Readable hG (w.move A a p).valid

def LowerStock (s : Slots J K) (w : Book P l m v J) (cheap : ¬ price v m ≤ #J) : Prop :=
  Collect N L ∧
  ∀ F ∈ N, Family m N omega L K F →
    ∃ (H : J → Mtx) (a : ∀ j, Accepted l m (H j)), Lists hG s F H ∧
      let b := w.down cheap H a
      S.groundSet (Set.range fun p => (b p).q) ∈ S.M ∧
      ∀ p, S.iso (b p).q ∈ G →
        let X := (b p).guest
        traceSet hG r X.bit ∈ N ∧ Legal m N omega L L (traceSet hG r X.bit) ∧
        ∀ i, Supported S l m X (H i)

theorem upper (B₀ : FiniteFrame N) (hl : L ∈ N) {s : Slots J K} {w : Plan P l m J}
    (stock : UpperStock hG s w) : RosterCovers m N omega L K := by
  obtain ⟨f,hosts,guest⟩ := stock
  refine ⟨_,f,packed _ _ hosts,?_⟩
  intro D hd d
  obtain ⟨A,a,t,code,ok⟩ := guest _ hd d
  obtain ⟨p,hp⟩ := hitRange hG _ (fun p => (w.move A a p).sub) code
  let b := w.move A a p
  refine ⟨_,s.mem b.slot,_,(hosts b.slot).1,ZFSet.mem_range_self b.slot,_,(ok p hp).graph,?_⟩
  exact readMap hG B₀ hl d.1 (hosts b.slot).2.1 t (traceSet_trace hG _) b.valid (ok p hp)
    ⟨b.q,hp,le_rfl⟩

theorem lower (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    {s : Slots J K} {w : Book P l m v J} {cheap : ¬ price v m ≤ #J}
    (stock : LowerStock hG s w cheap) : ¬ RosterCovers m N omega L K := by
  rintro ⟨F,hf,fam,serve⟩
  obtain ⟨H,a,t,code,ok⟩ := stock.2 F hf fam
  let b := w.down cheap H a
  obtain ⟨p,hp⟩ := hitRange hG _ (fun p => (b p).sub) code
  obtain ⟨hd,d,tests⟩ := ok p hp
  obtain ⟨x,hx,Y,hy,entry,E,he,map⟩ := serve _ hd d
  obtain ⟨j,rfl⟩ := s.onto _ hx
  obtain ⟨q,hq,f,valid⟩ := liftMap hG hM ho hl stock.1 hd hy he d.1 (family_entry fam entry).2.2.1
    (traceSet_trace hG _) (t j Y entry) map (tests j) _ hp
  exact (b p).bad q hq j f valid

end IU1712.Code
end
