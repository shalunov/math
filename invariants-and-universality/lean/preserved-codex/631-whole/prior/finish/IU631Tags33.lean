import IU631Sections
import Crosswalk
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open IU633FO IU631FO.Iso
variable (I : Iso M Z) (h : κ.toZFSet ∈ L)
theorem tagMem (a : Tag κ) : M.mem (I.tag h a) (I.inn h) :=
  (I.tags h _).mpr ⟨a,rfl⟩
theorem tagLess (a b : Tag κ) : M.mem (I.tag h a) (I.tag h b) ↔ a < b := by
  rw [I.elem,I.tagOut,I.tagOut]
  exact Ordinal.toZFSet_mem_toZFSet_iff
theorem transO {x y : M.obj} {μ : Ordinal.{0}} (e : I.out y = μ.toZFSet)
    (m : M.mem x y) : M.sub x y := by
  rw [I.elem,e,Ordinal.mem_toZFSet_iff] at m
  obtain ⟨a,ha,ea⟩ := m
  intro z hz
  rw [I.elem,← ea,Ordinal.mem_toZFSet_iff] at hz
  obtain ⟨d,hd,ed⟩ := hz
  rw [I.elem,e,Ordinal.mem_toZFSet_iff]
  exact ⟨d,hd.trans ha,ed⟩
theorem tagOrd : (model M).ordinal (I.inn h) := by
  constructor
  · intro x hx
    refine ⟨transO I (I.back h) hx,?_⟩
    obtain ⟨a,rfl⟩ := (I.tags h _).mp hx
    exact fun _ hy => transO I (μ:=a.val) (I.tagOut h a) hy
  · rintro U sub ⟨x,hx⟩
    let S := {a | M.mem (I.tag h a) U}
    obtain ⟨a,rfl⟩ := (I.tags h _).mp (sub _ hx)
    have ne : S.Nonempty := ⟨a,hx⟩
    let k := wellFounded_lt.min S ne
    refine ⟨I.tag h k,wellFounded_lt.min_mem S ne,?_⟩
    intro y hy
    obtain ⟨t,rfl⟩ := (I.tags h _).mp (sub _ hy)
    have le : k ≤ t := le_of_not_gt (wellFounded_lt.not_lt_min S (show t ∈ S from hy))
    exact le.eq_or_lt.imp (congrArg _) (tagLess I h _ _).mpr

theorem tagCard (init : InitialIn Z h) :
    ∀ a, M.mem a (I.inn h) → ¬ (model M).full (I.inn h) a := by
  intro x hx f
  obtain ⟨a,rfl⟩ := (I.tags h _).mp hx
  obtain ⟨e,v,i,k⟩ := (Chart.direct I (K Z h) (ki Z h)).decode33 f
  refine init a.val a.property e v (fun b => (tagLess I h _ _).mp ?_) i
  have u : e b ∈ Set.range e := ⟨b,rfl⟩
  rw [k] at u
  exact u

theorem tagBig (size : IU631.omega < κ) : M.mem M.omega (I.inn h) := by
  rw [I.elem,I.back,I.omega]
  have e : IU631.omega.toZFSet = om := by
    ext t
    rw [Ordinal.mem_toZFSet_iff,om,ZFSet.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,Ordinal.natCast_lt_omega0 n,rfl⟩
  rw [← e]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr size

theorem fromCof (cf : (model M).omegaCofinal M.omega (I.inn h)) : CofinalOmega Z h := by
  obtain ⟨g,⟨sub,single,tot⟩,cof⟩ := cf
  have ex (i : ℕ) : ∃ a, M.mem (M.ordered (liftN (M:=M) i).v (I.tag h a)) g := by
    obtain ⟨y,hy,ed⟩ := tot _ (liftN (M:=M) i).ok
    obtain ⟨a,rfl⟩ := (I.tags h _).mp hy
    exact ⟨a,ed⟩
  choose f hf using ex
  refine ⟨f,⟨I.out g,I.inside g,?_⟩,?_⟩
  · intro i t
    change pair (IU1082.nat i) t ∈ I.out g ↔ t = (K Z h).c (f i)
    rw [← I.lift,← I.tagOut]
    constructor
    · intro e
      obtain ⟨p,m,hp⟩ := I.onto e
      obtain ⟨x,y,rfl,_,_⟩ := (cart_spec (M:=M) _ _ _).mp (sub _ hp)
      rw [I.ordered] at m
      obtain ⟨eq,r⟩ := ZFSet.pair_injective m
      obtain rfl := I.inj eq
      exact r.symm.trans (congrArg I.out (single hp (hf i)))
    · rintro rfl
      rw [← I.ordered,← I.elem]
      exact hf i
  · intro a
    obtain ⟨i,y,e,m⟩ := cof _ (tagMem I h a)
    obtain ⟨x,z,eq,hx,_⟩ := (cart_spec (M:=M) _ _ _).mp (sub _ e)
    obtain ⟨rfl,rfl⟩ := IU823FO.op_inj (M:=M) eq
    obtain ⟨n,k⟩ := I.standard ⟨i,hx⟩
    have u : (liftN (M:=M) n).v = i := congrArg IU823FO.N.v k
    have l := hf n
    rw [u] at l
    exact ⟨n,((tagLess I h _ _).mp ((single e l) ▸ m)).le⟩

end IU631Final
