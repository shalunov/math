import InternalScale1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
variable {P : InternalForcing M} {X k : ZFSet.{u}} (B : GroundZF M)
    (h : IsCohen M X k P) (hk : k ∈ M) (hi : ClosedSucc k)
    (hx : X ∈ M) (hb : digits.{u} ∈ M)

include h in
theorem IsCohen.typed (p : P.Conditions) :
    ∃ d, d ⊆ X ∧ IsFunc d digits p.val := by
  obtain ⟨_,d,_,hs,_,hf⟩ := (h.cond _).mp p.property
  exact ⟨d,hs,hf⟩

include h hi in
theorem IsCohen.blank : (∅ : ZFSet.{u}) ∈ M → ∅ ∈ P.carrier := by
  intro e
  exact (h.cond _).mpr ⟨e,_,e,(fun _ hz => (notMem_empty _ hz).elim),
    ⟨_,hi.1,_,e,empty_func _,fun _ _ _ hz => (notMem_empty _ hz).elim⟩,empty_func _⟩

include B h hk hi hx hb in
theorem IsCohen.add (p : P.Conditions) {x b : ZFSet.{u}} (ax : x ∈ X) (ab : b ∈ digits)
    (fresh : ∀ v, pair x v ∉ p.val) :
    ∃ q : P.Conditions, P.le q p ∧ q.val = insert (pair x b) p.val := by
  let U := ground_space P B
  obtain ⟨hp,d,hd,hdx,hs,hf⟩ := (h.cond _).mp p.property
  have e : x ∉ d := fun he => by
    obtain ⟨v,hv,_⟩ := hf.2 x he
    exact fresh v hv
  have xm := U.down hx ax
  have hq : insert (pair x b) p.val ∈ P.carrier := by
    apply (h.cond _).mpr
    refine ⟨insert_in U (U.pairing xm (U.down hb ab)) hp,_,insert_in U xm hd,?_,
      small_insert U hk hi xm hs,func_insert hf e ab⟩
    intro y hy
    exact (mem_insert_iff.mp hy).elim (fun t => t.symm ▸ ax) (fun t => hdx t)
  exact ⟨⟨_,hq⟩,(h.order _ _).mpr (fun _ => mem_insert_of_mem _),rfl⟩

include B h hk hi hx hb in
theorem IsCohen.total {G : Set P.Conditions} (g : Generic P G) (x) (ax : x ∈ X) :
    ∃ p ∈ G, ∃ b, pair x b ∈ p.val := by
  let U := ground_space P B
  have v := two (U.down hx ax) hb
  obtain ⟨D,hD,hd⟩ := select U P.carrier_mem v
    (Test.someIn U (parameter v 1) (Test.edge U (parameter v 0).up Slot.new input.up))
  obtain ⟨p,hp,hp'⟩ := g.meets hD (fun y hy => ((hd y).mp hy).1) (by
    intro p
    by_cases h0 : ∃ b, pair x b ∈ p.val
    · obtain ⟨b,hb'⟩ := h0
      obtain ⟨_,_,hf⟩ := h.typed p
      exact ⟨p,P.refl p,(hd _).mpr ⟨p.property,b,(pair_mem_prod.mp (hf.1 hb')).2,hb'⟩⟩
    obtain ⟨q,hq,e⟩ := IsCohen.add B h hk hi hx hb p ax zero_digit
      (fun b ht => h0 ⟨b,ht⟩)
    exact ⟨q,hq,(hd _).mpr ⟨q.property,∅,zero_digit,by change pair x ∅ ∈ q.val; rw [e]; exact mem_insert _ _⟩⟩)
  obtain ⟨_,b,_,hpb⟩ := (hd _).mp hp'
  exact ⟨p,hp,b,hpb⟩

def GenericFunction (P : InternalForcing M) (X σ : ZFSet.{u}) :=
  σ ∈ M ∧ HereditaryName P σ ∧ ∀ {G : Set P.Conditions}, Generic P G →
    val P G σ ∈ extension P G ∧ IsFunc X digits (val P G σ) ∧
      ∀ z, z ∈ val P G σ ↔ ∃ p ∈ G, z ∈ p.val

include B h hk hi hx hb in
theorem IsCohen.realize : ∃ σ, GenericFunction P X σ := by
  let U := ground_space P B
  let f := fun x p : ZFSet.{u} => x ∈ p
  let T := relation (prod X digits) P.carrier f
  have ht : T ∈ M := relation_mem U (U.prod hx hb) P.carrier_mem (two hx hb)
    (Test.mem Slot.new.up Slot.new)
  obtain ⟨σ,hs⟩ := read_set P B (U.prod hx hb) ht
  refine ⟨σ,hs.1,hs.2.1,fun {G} g => ⟨reads_mem P hs,?_⟩⟩
  have read (z) : z ∈ val P G σ ↔ ∃ p ∈ G, z ∈ p.val := by
    rw [hs.2.2 g]
    refine ⟨fun ⟨_,p,hp,hz⟩ => ⟨p,hp,(rel_mem.mp hz).2.2⟩,?_⟩
    rintro ⟨p,hp,hz⟩
    obtain ⟨_,hd,hf⟩ := h.typed p
    have he : z ∈ prod X digits := by
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (hf.1 hz)
      exact pair_mem_prod.mpr ⟨hd hx,hy⟩
    exact ⟨he,p,hp,rel_mem.mpr ⟨he,p.property,hz⟩⟩
  exact ⟨generic_function g Subtype.val (IsCohen.typed h)
    (fun p q => (h.order p q).mp) (IsCohen.total B h hk hi hx hb g) read,read⟩

end IU1634.Internal
