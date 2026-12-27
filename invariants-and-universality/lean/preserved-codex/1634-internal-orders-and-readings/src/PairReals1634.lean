import BitDense1634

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

variable {P R : InternalForcing M} {V f r : ZFSet.{u}} (U : Space M)
    (h : IsPair P V f r R) {G : Set R.Conditions}

def BitRead (R : InternalForcing M) (V σ : ZFSet.{u}) :=
  σ ∈ M ∧ HereditaryName R σ ∧ RealBank R V σ ∧
  ∀ {G : Set R.Conditions}, Generic R G →
    val R G σ ∈ extension R G ∧ IsFunc (prod V omega) digits (val R G σ) ∧
      ∀ z, z ∈ val R G σ ↔ ∃ x ∈ G, ∃ b, HasBits M x.val b ∧ z ∈ b

include h in
theorem pair_bits (B : GroundZF M) (hw : omega ∈ M) (hv : V ∈ M) (hb : digits.{u} ∈ M) :
    ∃ σ, BitRead R V σ := by
  let u := ground_space R B
  have hm := u.prod (u.prod hv hw) hb
  let X := prod (prod V omega) digits
  let T := relation X R.carrier (fun z x => ∃ b ∈ M, HasBits M x b ∧ z ∈ b)
  have ht : T ∈ M := relation_mem u hm R.carrier_mem (two hv hw)
    (Test.ex ((hasBitsTest u Slot.new.up Slot.new).and (Test.mem Slot.new.up.up Slot.new)))
  obtain ⟨σ,k⟩ := read_set R B hm ht
  have read {G : Set R.Conditions} (g : Generic R G) (z) :
      z ∈ val R G σ ↔ ∃ x ∈ G, ∃ b, HasBits M x.val b ∧ z ∈ b := by
    rw [k.2.2 g]
    constructor
    · rintro ⟨_,x,hx,s⟩
      obtain ⟨_,_,b,_,f,hb⟩ := rel_mem.mp s
      exact ⟨x,hx,b,f,hb⟩
    rintro ⟨x,hx,b,a,hz⟩
    obtain ⟨p,c,i,j,l⟩ := h.entry x
    have e := l.unique a
    subst c
    obtain ⟨sub,m,_⟩ := fin_mem.mp l.bits
    exact ⟨sub hz,x,hx,rel_mem.mpr ⟨sub hz,x.property,b,m,a,hz⟩⟩
  have func {G : Set R.Conditions} (g : Generic R G) :
      IsFunc (prod V omega) digits (val R G σ) := by
    refine ⟨fun z hz => ((k.2.2 g z).mp hz).1,fun t ht => ?_⟩
    obtain ⟨x,hx,b,l,d,v⟩ := pair_total u h hw hv hb g ht
    refine ⟨d,(read g _).mpr ⟨x,hx,b,l,v⟩,fun e he => ?_⟩
    obtain ⟨y,hy,c,m,w⟩ := (read g _).mp he
    obtain ⟨z,_,a,a'⟩ := g.directed hx hy
    obtain ⟨p,b',i,j,s⟩ := h.entry z
    have d' := bit_mono h a l (s.read u) v
    have e' := bit_mono h a' m (s.read u) w
    have sub := (fin_mem.mp s.bits).1
    exact s.func _ (u.down (u.prod hv hw) ht)
      _ (u.down hb (pair_mem_prod.mp (sub e')).2)
      _ (u.down hb (pair_mem_prod.mp (sub d')).2) e' d'
  refine ⟨σ,k.1,k.2.1,?_,fun {G} g => ⟨reads_mem R k,func g,read g⟩⟩
  intro G g
  have st := stock_in_extension R g B.basic
  refine bank (generic_space B g) (st hv) (st hw) (reads_mem R k) (func g) ?_
  intro s hs t ht ne
  obtain ⟨x,hx,b,d,n,hn,l,m⟩ := pair_split u h hw hv hb g hs ht ne
  exact ⟨n,hn,(read g _).mpr ⟨_,hx,_,d,l⟩,(read g _).mpr ⟨_,hx,_,d,m⟩⟩


end IU1634.Internal
