import ThinSwitch1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S i j x H W : ZFSet.{u}} {P : Plain M a b c}
    {G : Set P.full.Conditions}

def ThinHas (M w i x : ZFSet.{u}) := ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M,
  Pieces M w A R D S ∧ pair i x ∈ S

theorem thin_raw (e : ThinHas M (Raw p A R D S) i x) : pair i x ∈ S := by
  obtain ⟨_,_,_,_,_,_,_,_,m,f⟩ := e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw m
  exact f

include B in
theorem words_exist (v : Levels M l a b c t) (g : Generic P.full G) :
    ∃ W ∈ extension P.full G, ∀ i ∈ c, ∀ x ∈ a,
      pair i x ∈ W ↔ ∃ p ∈ G, ThinHas M p.val i x := by
  let L := relation (prod c a) P.full.carrier (fun z p =>
    ∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ ThinHas M p i x)
  have m := B.space.prod v.third.1 v.first.1
  have lm : L ∈ M := B.rel m P.full.carrier_mem (by unfold ThinHas Pieces; internal_def; exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  obtain ⟨σ,e⟩ := read_set P.full B.axioms m lm
  refine ⟨_,reads_mem P.full e,?_⟩
  intro i u x n
  have y := pair_mem_prod.mpr ⟨u,n⟩
  rw [e.2.2 g]
  constructor
  · rintro ⟨_,p,r,t⟩
    obtain ⟨_,_,_,_,_,_,h,k⟩ := rel_mem.mp t
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    exact ⟨p,r,k⟩
  exact fun ⟨p,r,t⟩ => ⟨y,p,r,rel_mem.mpr ⟨y,p.property,_,B.transitive v.third.1 u,
    _,B.transitive v.first.1 n,rfl,t⟩⟩

theorem activates_lock (q z : P.full.Conditions) (l : P.full.le z q) (u : x ∈ b)
    (h : Activates M q.val i j x) : ThinHas M q.val i x ∧ ¬ ThinHas M z.val j x := by
  obtain ⟨_,_,_,_,_,e,m⟩ := to_form P q.property
  obtain ⟨_,_,_,_,_,f,n⟩ := to_form P z.property
  obtain rfl : q = ⟨_,m.mem⟩ := Subtype.ext e
  obtain rfl : z = ⟨_,n.mem⟩ := Subtype.ext f
  obtain ⟨_,a,_,r,_,d,_,s,k,t,w,no,y,_,c,ne,g⟩ := h
  refine ⟨⟨_,a,_,r,_,d,_,s,k,t⟩,?_⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw k
  have locks := (n.extract m l).2.2
  exact fun e => no (((locks.2.2 j w y c ne x u).mp ⟨thin_raw e,locks.2.1 g⟩).1)

include B in
theorem thin_mono (q z : P.full.Conditions) (l : P.full.le z q) (h : ThinHas M q.val i x) :
    ThinHas M z.val i x := by
  obtain ⟨_,_,_,_,_,e,m⟩ := to_form P q.property
  obtain ⟨_,_,_,_,_,f,n⟩ := to_form P z.property
  obtain rfl : q = ⟨_,m.mem⟩ := Subtype.ext e
  obtain rfl : z = ⟨_,n.mem⟩ := Subtype.ext f
  exact ⟨_,n.outer,_,n.top,_,n.inner,_,n.thin,n.pieces B,(n.extract m l).2.2.2.1 (thin_raw h)⟩


include B in
theorem covers_down (q z : P.full.Conditions) (l : P.full.le z q) (h : CoversTop M a q.val i) :
    CoversTop M a z.val i := by
  obtain ⟨_,_,_,_,_,e,m⟩ := to_form P q.property
  obtain ⟨_,_,_,_,_,f,n⟩ := to_form P z.property
  obtain rfl : q = ⟨_,m.mem⟩ := Subtype.ext e
  obtain rfl : z = ⟨_,n.mem⟩ := Subtype.ext f
  have k := (n.extract m l).2.1
  exact ⟨_,n.outer,_,n.top,_,n.inner,_,n.thin,n.pieces B,k.1 (covers_raw h).1,
    fun x e u => k.2.1 ((covers_raw h).2 x e u)⟩

include B in
theorem word_separation (v : Levels M l a b c t) (g : Generic P.full G)
    (u : i ∈ c) (w : j ∈ c) (ne : i ≠ j) (cov : ∃ p ∈ G, CoversTop M a p.val i) :
    ∃ x ∈ a, (∃ p ∈ G, ThinHas M p.val i x) ∧ ¬ ∃ p ∈ G, ThinHas M p.val j x := by
  obtain ⟨p,r,h⟩ := cov
  have im := B.transitive v.third.1 u
  have jm := B.transitive v.third.1 w
  have am := v.first.1
  let L := ZFSet.sep (fun q => ∃ x ∈ M, x ∈ a ∧ Activates M q i j x) P.full.carrier
  have lm : L ∈ M := B.sep P.full.carrier_mem (by unfold Activates Pieces; internal_def)
  obtain ⟨q,t,_,m⟩ := ground_meet_below B g lm p r (by
    intro y l
    obtain ⟨_,_,_,_,_,e,h'⟩ := to_form P y.property
    obtain rfl : y = ⟨_,h'.mem⟩ := Subtype.ext e
    obtain ⟨q,z,x,a,d⟩ := switch_dense B v h' (covers_down B p _ l h) u w ne
    exact ⟨q,z,mem_sep.mpr ⟨q.property,x,B.transitive am a,a,d⟩⟩)
  obtain ⟨_,x,_,a,d⟩ := mem_sep.mp m
  have xb := v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ a
  refine ⟨_,a,⟨q,t,(activates_lock q q (P.full.refl _) xb d).1⟩,?_⟩
  rintro ⟨s,m,e⟩
  obtain ⟨z,_,l,b⟩ := g.directed t m
  exact (activates_lock q z l xb d).2 (thin_mono B s z b e)

end IU1634.Internal
