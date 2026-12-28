import LMSWModels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {R : InternalForcing M} {I K H σ : ZFSet.{u}}

/-- A single system of ground antichains, with one chosen output for each
condition. Only a chain bound is required on the order, whose size may
exceed the codomain. No assertion of totality below a fixed condition. -/
structure GuestRows (R : InternalForcing M) (I K σ Z F : ZFSet.{u}) : Prop where
  ranked : Ranked M Z
  apart : CompatibleRow R I Z
  ground : F ∈ M
  table : IsFunc Z K F
  read : ∀ {G}, Generic R G → IsFunc I K (val R G σ) →
    ∀ i ∈ I, ∀ y, pair i y ∈ val R G σ ↔
      ∃ q ∈ G, pair i q.val ∈ Z ∧ pair (pair i q.val) y ∈ F

include B in
theorem Reading.guest_rows (h : Reading R I K σ H)
    (v : Square M K) (k : Below M I K) (ch : Chain R K) :
    ∃ Z F, GuestRows R I K σ Z F := by
  have hm := h.mem
  have im := h.left
  have km := h.right
  have pc := R.carrier_mem
  have po := R.order_mem
  let X := ZFSet.sep (fun z => ∃ i ∈ M, ∃ p ∈ M, z = pair i p ∧
    ∃ y ∈ M, Reports M H p i y) (prod I R.carrier)
  have xm : X ∈ M := B.sep (B.space.prod im pc) (by unfold Reports; internal_def)
  have sub : X ⊆ prod I R.carrier := fun _ a => (mem_sep.mp a).1
  have rx := Ranked.subset B (Ranked.mul B (v.rank im k) ch.ranked) xm sub
  let E := relation X X (Overlaps M R.carrier R.orderCode)
  have em : E ∈ M := B.rel xm xm (by unfold Overlaps CompatibleAt; internal_def)
  have edge {i} (j : i ∈ I) (p q r : R.Conditions)
      (u : pair i p.val ∈ X) (w : pair i q.val ∈ X)
      (a : R.le r p) (b : R.le r q) : pair (pair i p.val) (pair i q.val) ∈ E :=
    rel_mem.mpr ⟨u,w,_,B.transitive im j,_,R.down pc p.property,_,R.down pc q.property,
      rfl,rfl,_,R.down pc r.property,r.property,a,b⟩
  have rf (x) (j : x ∈ X) : pair x x ∈ E := by
    obtain ⟨i,u,p,b,rfl⟩ := mem_prod.mp (sub j)
    exact edge u ⟨p,b⟩ ⟨p,b⟩ ⟨p,b⟩ j j (R.refl _) (R.refl _)
  have sy (x) (a : x ∈ X) (y) (b : y ∈ X) (j : pair x y ∈ E) : pair y x ∈ E := by
    obtain ⟨_,_,i,im,p,pm,q,qm,e,f,d⟩ := rel_mem.mp j
    obtain ⟨r,rm,rc,rp,rq⟩ := d
    exact rel_mem.mpr ⟨b,a,i,im,q,qm,p,pm,f,e,r,rm,rc,rq,rp⟩
  obtain ⟨L,lm,s,w⟩ := B.gch _ km v.inf
  have step : StepBound M K L := ⟨v,lm,s,w⟩
  obtain ⟨Z,zm,d,hit⟩ := maximal_ground B step rx em rf sy
    (fun _ => overlap_limit B ch v im k xm sub)
  let T := relation Z K (fun z y => ∃ i ∈ M, ∃ p ∈ M, z = pair i p ∧ Reports M H p i y)
  have tm : T ∈ M := B.rel zm km (by unfold Reports; internal_def)
  obtain ⟨F,fm,f,choice⟩ := Ranked.pick B (v.rank km (B.idBound km)) zm tm (by
    intro z a
    obtain ⟨m,i,u,p,b,rfl,y,_,x,c,rfl,t⟩ := mem_sep.mp (d.1 a)
    have l := ((h.lookup ⟨p,(pair_mem_prod.mp m).2⟩ i y).mp t).2.1
    exact ⟨y,l,rel_mem.mpr ⟨a,l,i,u,p,b,rfl,_,c,rfl,t⟩⟩)
  refine ⟨Z,F,Ranked.subset B rx zm d.1,⟨fun _ a => sub (d.1 a),?_⟩,fm,f,?_⟩
  · intro i p q a b r u l m
    obtain ⟨j,x⟩ := pair_mem_prod.mp (sub (d.1 a))
    have y := (pair_mem_prod.mp (sub (d.1 b))).2
    exact (pair_inj.mp (d.2 _ a _ b (edge j ⟨p,x⟩ ⟨q,y⟩ ⟨r,u⟩ (d.1 a) (d.1 b) l m))).2
  intro G g func i j y
  have sound (q : R.Conditions) (a : q ∈ G) (t) (e : pair (pair i q.val) t ∈ F) :
      pair i t ∈ val R G σ := by
    obtain ⟨_,l,_,_,_,_,r,_,_,rfl,p⟩ := rel_mem.mp (choice e)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact (h.read B g j l).mpr ⟨q,a,p⟩
  refine ⟨?_,fun ⟨q,a,_,e⟩ => sound q a _ e⟩
  intro t
  have yk := (pair_mem_prod.mp (func.1 t)).2
  obtain ⟨p,gp,o⟩ := (h.read B g j yk).mp t
  have u := B.transitive im j
  have a := B.transitive km yk
  let W := ZFSet.sep (fun z => ∃ q ∈ M, q ∈ R.carrier ∧ pair i q ∈ Z ∧
    pair z q ∈ R.orderCode) R.carrier
  have wm : W ∈ M := B.sep pc (by internal_def)
  obtain ⟨r,gr,_,m⟩ := ground_meet_below B g wm p gp (by
    intro r rp
    have x : pair i r.val ∈ X := mem_sep.mpr ⟨pair_mem_prod.mpr ⟨j,r.property⟩,
      i,u,_,R.down pc r.property,rfl,y,a,_,B.space.pairing u a,rfl,
      h.down B (p := p) (q := r) rp o⟩
    obtain ⟨w,b,e⟩ := hit _ x
    obtain ⟨_,_,_,_,_,_,q,qm,eq,rfl,s,_,sc,sr,sq⟩ := rel_mem.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨⟨s,sc⟩,sr,mem_sep.mpr ⟨sc,q,qm,(pair_mem_prod.mp (sub (d.1 b))).2,b,sq⟩⟩)
  obtain ⟨_,q,_,c,b,l⟩ := mem_sep.mp m
  have gq := g.upward (q := ⟨q,c⟩) gr l
  obtain ⟨t',e,_⟩ := f.2 _ b
  exact ⟨_,gq,b,func_single func (sound _ gq _ e) t ▸ e⟩

end IU1634.Internal
