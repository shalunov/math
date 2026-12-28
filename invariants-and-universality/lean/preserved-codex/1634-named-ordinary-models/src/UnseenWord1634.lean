import RepresentationLaw1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t F Y Z L K σ τ T E : ZFSet.{u}}
    {P : Plain M a b c} {G : Set P.full.Conditions}

include B in
theorem missing_image (v : StepBound M a b) (z : AtMost M a Z) (fm : F ∈ M)
    (f : Injects b c F) : ∃ i ∈ b, ∃ x ∈ c, pair i x ∈ F ∧ x ∉ Z := by
  by_contra no
  apply v.next.2.1.2 _ v.next.1
  refine B.compose v.mem v.base.mem ⟨F,fm,⟨?_,f.1.2⟩,f.2⟩ z.2
  intro y e
  obtain ⟨i,t,x,u,rfl⟩ := mem_prod.mp (f.1.1 e)
  exact pair_mem_prod.mpr ⟨t,Classical.byContradiction fun n => no ⟨i,t,x,u,e,n⟩⟩

include B in
theorem unseen (v : Levels M l a b c t) (m : AtMost M a Z) (fm : F ∈ M)
    (f : Injects b c F) (p : P.full.Conditions) :
    ∃ i ∈ b, ∃ x ∈ c, pair i x ∈ F ∧ x ∉ Z ∧ ∃ q : P.full.Conditions,
      P.full.le q p ∧ CoversTop M a q.val x := by
  obtain ⟨_,_,_,_,_,e,h⟩ := to_form P p.property
  obtain rfl : p = ⟨_,h.mem⟩ := Subtype.ext e
  have k := (v.steps B).2.1
  have l := k.reduce B h.outer h.first.2.1
  have a' := AtMost.sum B m ⟨h.outer,l⟩ k.base
  obtain ⟨i,u,x,t,y,n⟩ := missing_image B k a' fm f
  obtain ⟨_,_,d,w,j,p⟩ := h.fresh B v t (fun g => n (mem_union.mpr (.inr g))) (k.base.self B)
    (fun _ s => k.next.2.1.1.1 _ k.next.1 _ s)
  exact ⟨i,u,x,t,y,fun g => n (mem_union.mpr (.inl g)),⟨_,d.mem⟩,
    d.le B h (P.add.refl _) w (locks_id _ _ _),_,d.outer,_,d.top,_,d.inner,_,d.thin,
    d.pieces B,j,fun z _ => p z⟩

include B in
theorem omit_word (v : Levels M l a b c t) (e : HostPlan P G E F T)
    (l : Reading P.full b b σ L) (k : Reading P.full a b τ K)
    (p : P.full.Conditions) (r : Respects P F T L K p)
    (d : DecidesAll P.full b L p) (h : DecidesAll P.full a K p) : False := by
  let Q := P.full
  have tr {x y z : Q.Conditions} (u : Q.le x y) (w : Q.le y z) : Q.le x z :=
    Q.trans (p := x) (q := y) (r := z) u w
  obtain ⟨z,zp,Y,ym,s,read⟩ := probe_capture B v k p h
  obtain ⟨Z,m,f⟩ := thin_support B v (v.steps B).2.1.base ym s
  obtain ⟨i,u,x,t,a,n,q,w,cov⟩ := unseen B v m e.rows e.indexed z
  obtain ⟨y,b,α,row⟩ := d q (tr w zp) i u
  obtain ⟨j,jm,o,g,yes,flip⟩ := reversible_point B v y t (covers_down B q y b cov)
  obtain ⟨s,sy,⟨β,_,col⟩,z',zo,zs⟩ := read o (tr g (tr b w)) j jm
  have yp := tr b (tr w zp)
  have zy := tr zo g
  obtain ⟨rr,ss,rz,rs,hit⟩ := (r z' (tr zy yp) i u j jm x α β a
    (l.down B (p := y) (q := z') zy row) (k.down B (p := s) (q := z') zs col)).1
    (thin_mono B o z' zo yes)
  obtain ⟨r',ry,no,keep⟩ := flip rr (tr rz zo)
  have r's := keep s (tr rz zs) (fun occ => n (f s.val sy x occ))
  have r'h := keep ss rs (e.avoids i x a α β ss hit)
  exact (r r' (tr ry yp) i u j jm x α β a
    (l.down B (p := y) (q := r') ry row) (k.down B (p := s) (q := r') r's col)).2 no ss r'h hit

end IU1634.Internal
