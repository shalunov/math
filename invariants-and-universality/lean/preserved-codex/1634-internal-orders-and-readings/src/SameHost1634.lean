import HostTrace1634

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

variable {P R : InternalForcing M} {X T σ V : ZFSet.{u}}

/- Re-read a ground relation in a continuation. Its value is the same
set, not merely an isomorphic copy of the intermediate graph. -/
def Revalue (P R : InternalForcing M) (σ τ : ZFSet.{u}) :=
  τ ∈ M ∧ HereditaryName R τ ∧ ∀ {G : Set R.Conditions}, Generic R G →
    val R G τ = val P (restrictFilter P G) σ

theorem Above.reread (h : Above P R) (B : GroundZF M) (hx : X ∈ M)
    (ht : T ∈ M) (read : Reads P X T σ) : ∃ τ, Revalue P R σ τ := by
  let U := ground_space R B
  let w := (two P.order_mem ht).cons P.carrier_mem
  let v := (w.cons R.carrier_mem).cons hx
  let f := fun x r => ∃ p ∈ P.carrier, ∃ d ∈ M, r = pair p d ∧
    ∃ q ∈ P.carrier, pair p q ∈ P.orderCode ∧ pair x q ∈ T
  have hm : relation X R.carrier f ∈ M := relation_mem U hx R.carrier_mem w
    (Test.someIn U (parameter v 2).up.up (Test.ex
      ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up).and
        (Test.someIn U (parameter v 2).up.up.up.up
          ((Test.edge U Slot.new.up.up Slot.new (parameter v 3).up.up.up.up.up).and
            (Test.edge U Slot.new.up.up.up.up Slot.new (parameter v 4).up.up.up.up.up))))))
  obtain ⟨τ,k⟩ := read_set R B hx hm
  refine ⟨τ,k.1,k.2.1,fun {G} g => ZFSet.ext (fun x => ?_)⟩
  rw [k.2.2 g, read.2.2 (h.generic U g)]
  constructor
  · rintro ⟨a,r,hr,l⟩
    obtain ⟨_,_,p,hp,d,hd,e,q,hq,le,m⟩ := rel_mem.mp l
    exact ⟨a,⟨_,hq⟩,⟨r,hr,⟨_,hp⟩,d,hd,e,le⟩,m⟩
  rintro ⟨a,q,⟨r,hr,p,d,hd,e,le⟩,m⟩
  exact ⟨a,r,hr,rel_mem.mpr ⟨a,r.property,_,p.property,d,hd,e,_,q.property,le,m⟩⟩

def SameHost (P R : InternalForcing M) (V σ τ : ZFSet.{u}) :=
  Revalue P R σ τ ∧ ∀ {G : Set R.Conditions}, Generic R G →
    Generic P (restrictFilter P G) ∧ val R G τ ∈ extension R G ∧ Simple V (val R G τ)

theorem ActualHost.lift (h : ActualHost P V σ) (B : GroundZF M) (hv : V ∈ M)
    (a : Above P R) : ∃ τ, SameHost P R V σ τ := by
  have u := ground_space R B
  obtain ⟨τ,t⟩ := a.reread B (u.prod hv hv) (trace_ground u P hv) h.1
  refine ⟨τ,t,fun {G} g => ⟨a.generic u g,(mem_extension R G _).mpr ⟨_,t.1,t.2.1,rfl⟩,?_⟩⟩
  rw [t.2.2 g]
  exact h.2 (a.generic u g)

theorem same_initial {R' : InternalForcing M} {τ τ'}
    (h : SameHost P R V σ τ) (k : SameHost P R' V σ τ')
    {G : Set R.Conditions} {G' : Set R'.Conditions}
    (g : Generic R G) (g' : Generic R' G')
    (e : restrictFilter P G = restrictFilter P G') : val R G τ = val R' G' τ' := by
  rw [h.1.2.2 g,k.1.2.2 g',e]


end IU1634.Internal
