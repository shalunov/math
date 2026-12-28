import M3CohenTransfer1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {P : InternalForcing M}
    {Z Y F : ZFSet.{u}}

def UnderBranch (M C O Z F i x : ZFSet.{u}) :=
  ∃ p ∈ M, p ∈ C ∧ pair i p ∈ Z ∧
  ∃ a ∈ M, pair (pair i p) a ∈ F ∧
  ∃ y ∈ M, ∃ r ∈ M, x = pair y r ∧ r ∈ C ∧ pair r p ∈ O ∧
  ∃ q ∈ M, q ∈ C ∧ pair y q ∈ a ∧ pair r q ∈ O

include B W in
/-- Mix the selected hereditary names along one antichain in the
original order. The value is exactly the selected name at a hit. -/
theorem mix_at_zero (z : Z ∈ M) (u : CompatibleRow P omega Z) (m : Y ∈ M)
    (n : ∀ a ∈ Y, HereditaryName P a) (fm : F ∈ M) (f : IsFunc Z Y F) :
    ∃ τ ∈ M, HereditaryName P τ ∧ ∀ G, Generic P G →
      ∀ p ∈ G, pair ∅ p.val ∈ Z → ∀ a, pair (pair ∅ p.val) a ∈ F →
        val P G τ = val P G a := by
  let X := sUnion (sUnion (sUnion Y))
  have xm := W.unions (W.unions (W.unions m))
  have pc := P.carrier_mem
  have po := P.order_mem
  have zr := B.transitive B.nat omega_zero
  let τ := ZFSet.sep (UnderBranch M P.carrier P.orderCode Z F ∅) (prod X P.carrier)
  have tm : τ ∈ M := by
    have l := (((two z fm).cons pc).cons po).cons zr
    have w := B.space
    exact coded w (w.prod xm pc) l (by unfold UnderBranch; space_def w l; exact input.up.up.up.up)
  have child {a x q} (h : a ∈ Y) (b : pair x q ∈ a) : x ∈ X := by
    exact mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨a,h,b⟩,mem_insert _ _⟩,
      mem_singleton.mpr rfl⟩
  refine ⟨τ,tm,?_,?_⟩
  · rw [hereditaryName_iff]
    intro d l
    obtain ⟨_,_,_,_,_,a,_,v,y,_,r,_,rfl,k,_,q,_,_,t,_⟩ := mem_sep.mp l
    exact ⟨y,⟨r,k⟩,rfl,hereditary_child P (n a (pair_mem_prod.mp (f.1 v)).2)
      (p := q) t⟩
  intro G g p gp hp a ha
  have ay := (pair_mem_prod.mp (f.1 ha)).2
  apply ZFSet.ext
  intro d
  rw [mem_val,mem_val]
  constructor
  · rintro ⟨x,r,k,gr,rfl⟩
    obtain ⟨_,s,_,sc,t,b,_,v,_,_,_,_,e,_,rs,q,_,qc,o,rq⟩ := mem_sep.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨w,_,wr,wp⟩ := g.directed gr gp
    have eq := u.2 _ _ _ t hp _ w.property (P.trans (p := w) (q := r) (r := ⟨s,sc⟩) wr rs) wp
    subst s
    have e := func_single f v ha
    subst b
    exact ⟨_,⟨q,qc⟩,o,g.upward gr rq,rfl⟩
  rintro ⟨x,q,k,gq,rfl⟩
  obtain ⟨r,gr,rp,rq⟩ := g.directed gp gq
  have b := child ay k
  have xg := B.transitive xm b
  have pg := P.down pc p.property
  refine ⟨x,r,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,r.property⟩,_,pg,p.property,hp,
    a,B.transitive m ay,ha,_,xg,_,P.down pc r.property,rfl,r.property,rp,
    _,P.down pc q.property,q.property,k,rq⟩,gr,rfl⟩

end IU1634.Internal
