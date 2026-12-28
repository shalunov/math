import GraphGuests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {b S : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions} (B : Ground M l)

include B in
theorem ClosedIn.sequences (d : ClosedIn P) (g : Generic P G) (bm : b ∈ M)
    (s : Sequences M omega b S) : Sequences (extension P G) omega b S := by
  have inc := stock_in_extension P g B.axioms.basic
  refine ⟨inc s.1,?_⟩
  intro F
  rw [s.2]
  refine ⟨fun h => ⟨inc h.1,h.2⟩,?_⟩
  rintro ⟨m,f⟩
  obtain ⟨σ,sm,sn,rfl⟩ := (mem_extension P G _).mp m
  obtain ⟨H,t⟩ := matrix_exists B P B.nat bm sm
  have h : Reading P omega b σ H := ⟨t,sm,sn,B.nat,bm⟩
  obtain ⟨p,r,k⟩ := h.total B g f
  let T := relation omega P.carrier (fun i x => Supplies M H x i)
  have hm := h.mem
  have tm : T ∈ M := B.rel B.nat P.carrier_mem (by unfold Supplies Reports; internal_def)
  obtain ⟨q,l,_,a⟩ := d.meet B B.nat (B.idBound B.nat) tm g p r (by
    intro i j x e
    obtain ⟨y,m,w⟩ := k x e i j
    exact ⟨y,m,rel_mem.mpr ⟨j,y.property,(h.supply B y i).mpr w⟩⟩) (by
      intro i j x y e m
      obtain ⟨z,v⟩ := (h.supply B x i).mp (rel_mem.mp m).2.2
      exact rel_mem.mpr ⟨j,y.property,(h.supply B y i).mpr ⟨z,h.down B e v⟩⟩)
  have pm := P.down P.carrier_mem q.property
  let Y := ZFSet.sep (fun z => pair q.val z ∈ H) (prod omega b)
  have ym : Y ∈ M := B.sep (B.space.prod B.nat bm) (by internal_def)
  have eq : val P G σ = Y := by
    apply ZFSet.ext
    intro z
    constructor
    · intro e
      obtain ⟨i,j,v,_,rfl⟩ := mem_prod.mp (f.1 e)
      obtain ⟨y,t⟩ := (h.supply B q i).mp (rel_mem.mp (a _ j)).2.2
      have u := (h.read B g j ((h.lookup _ _ _).mp t).2.1).mpr ⟨q,l,t⟩
      exact mem_sep.mpr ⟨f.1 e,func_single f u e ▸ t⟩
    intro u
    obtain ⟨m,e⟩ := mem_sep.mp u
    obtain ⟨i,j,v,k,rfl⟩ := mem_prod.mp m
    exact (h.read B g j k).mpr ⟨q,l,e⟩
  exact ⟨eq.symm ▸ ym,f⟩

end IU1634.Internal
