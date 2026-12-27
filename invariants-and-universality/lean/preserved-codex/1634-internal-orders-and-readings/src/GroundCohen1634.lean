import ActualNames1634
import IU1772Arithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M : ZFSet.{u}}

/- Size witnesses are injections in the ground. In particular an
externally countable transitive M does not change the support bound. -/
variable {A : Type (u+1)} {e : Env M A} {a x y b z : A → ZFSet.{u}} (U : Space M)

def Small (M k d : ZFSet.{u}) := ∃ i ∈ k, ∃ f ∈ M, Injects d i f

def smallTest (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => Small M (x w) (y w)) :=
  Test.someIn U hx (Test.ex (Test.inj U hy.up.up Slot.new.up Slot.new))

def Partial (M X k p : ZFSet.{u}) :=
  ∃ d ∈ M, d ⊆ X ∧ Small M k d ∧ IsFunc d digits p

def carrier (M X k : ZFSet.{u}) :=
  ZFSet.sep (Partial M X k) (ZFSet.sep (fun p => p ∈ M) (powerset (prod X digits)))

variable {X k p q d w : ZFSet.{u}}

theorem carrier_iff : p ∈ carrier M X k ↔ p ∈ M ∧ Partial M X k p := by
  rw [carrier,mem_sep,mem_sep,mem_powerset]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨hp,h⟩ => ⟨⟨?_,hp⟩,h⟩⟩
  obtain ⟨d,_,hd,_,hf⟩ := h
  intro t ht
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp (hf.1 ht)
  exact pair_mem_prod.mpr ⟨hd hi,hj⟩

include U in
theorem carrier_in (hX : X ∈ M) (hk : k ∈ M) (hb : digits.{u} ∈ M) :
    carrier M X k ∈ M := by
  obtain ⟨D,hD,hd⟩ := U.power (U.prod hX hb)
  have hv := (two hk hb).cons hX
  have h : Test (root M (push X (push k (fun _ => digits)))) (Partial M X k) :=
    Test.ex ((subtest U Slot.new (parameter hv 0).up).and
      ((smallTest U (parameter hv 1).up Slot.new).and
        (Test.func U Slot.new (parameter hv 2).up input.up)))
  obtain ⟨C,hC,he⟩ := U.restrict hD hv h (by
    intro z hz hh
    exact (hd _).mpr ⟨hz,((mem_powerset.mp (mem_sep.mp
      (mem_sep.mp (carrier_iff.mpr ⟨hz,hh⟩)).1).1))⟩)
  exact (ZFSet.ext fun z => (he z).trans carrier_iff.symm) ▸ hC

def Cohen (hX : X ∈ M) (hk : k ∈ M) (hb : digits.{u} ∈ M) : InternalForcing M :=
  let h := carrier_in U hX hk hb
  orderIn U h (F := fun p q => q ⊆ p)
    (relation_mem U h h (two h h) (subtest U Slot.new Slot.new.up))
    (fun _ _ _ ht => ht) (fun _ _ _ _ _ _ hp hq _ ht => hp (hq ht))

structure IsCohen (M X k : ZFSet.{u}) (P : InternalForcing M) : Prop where
  cond : ∀ p, p ∈ P.carrier ↔ p ∈ M ∧ Partial M X k p
  order : ∀ p q : P.Conditions, P.le p q ↔ q.val ⊆ p.val

theorem cohen_actual (hX : X ∈ M) (hk : k ∈ M) (hb : digits.{u} ∈ M) :
    IsCohen M X k (Cohen U hX hk hb) :=
  ⟨fun _ => carrier_iff,fun p q => ⟨fun h => (rel_mem.mp h).2.2,
    fun h => rel_mem.mpr ⟨p.property,q.property,h⟩⟩⟩

theorem insert_injection {x f i : ZFSet.{u}} (h : Injects d i f) (hx : x ∉ d) :
    Injects (insert x d) (insert i i) (insert (pair x i) f) := by
  have lift : IsFunc d (insert i i) f := by
    refine ⟨?_,h.1.2⟩
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp (h.1.1 he)
    exact pair_mem_prod.mpr ⟨hu,mem_insert_of_mem _ hv⟩
  refine ⟨func_insert lift hx (mem_insert _ _),fun a b c ha hb => ?_⟩
  rcases mem_insert_iff.mp ha with e|e <;> rcases mem_insert_iff.mp hb with t|t
  · exact (pair_inj.mp e).1.trans (pair_inj.mp t).1.symm
  · exact (mem_irrefl i ((pair_inj.mp e).2 ▸ (pair_mem_prod.mp (h.1.1 t)).2)).elim
  · exact (mem_irrefl i ((pair_inj.mp t).2 ▸ (pair_mem_prod.mp (h.1.1 e)).2)).elim
  exact h.2 a b c e t

def ClosedSucc (k : ZFSet.{u}) := ∅ ∈ k ∧ ∀ i ∈ k, insert i i ∈ k

include U in
theorem small_insert (hk : k ∈ M) (hi : ClosedSucc k) (hx : w ∈ M) (hd : Small M k d) :
    Small M k (insert w d) := by
  by_cases h : w ∈ d
  · have e : insert w d = d := ZFSet.ext fun z => by
      rw [mem_insert_iff]; exact or_iff_right_of_imp (fun e => e.symm ▸ h)
    rwa [e]
  obtain ⟨i,hik,f,hf,hinj⟩ := hd
  exact ⟨_,hi.2 i hik,_,insert_in U (U.pairing hx (U.down hk hik)) hf,insert_injection hinj h⟩

end IU1634.Internal
