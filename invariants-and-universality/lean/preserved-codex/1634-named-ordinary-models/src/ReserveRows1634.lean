import FreshRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i j F x w H : ZFSet.{u}} {P : Plain M a b c}

def CoversTop (M a w x : ZFSet.{u}) :=
  ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M, Pieces M w A R D S ∧
    x ∈ A ∧ ∀ z ∈ M, z ∈ a → pair x z ∈ R

def RowPool (M c F i x : ZFSet.{u}) :=
  ∃ j ∈ M, j ∈ c ∧ ∃ z ∈ M, z = pair i j ∧ pair z x ∈ F

def Recruit (M a c F z w : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ RowPool M c F i x ∧ CoversTop M a w x

theorem covers_raw {p A R D S} (h : CoversTop M a (Raw p A R D S) x) :
    x ∈ A ∧ ∀ z ∈ M, z ∈ a → pair x z ∈ R := by
  obtain ⟨_,_,_,_,_,_,_,_,e,d⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw e
  exact d

include B in
theorem coverage_dense (v : Levels M l a b c t) (fm : F ∈ M)
    (f : Injects (prod c c) c F) (u : i ∈ c) (p : P.full.Conditions) :
    ∃ q : P.full.Conditions, P.full.le q p ∧ ∃ x ∈ c, RowPool M c F i x ∧ CoversTop M a q.val x := by
  obtain ⟨r,A,R,D,S,e,h⟩ := to_form P p.property
  obtain rfl : p = ⟨_,h.mem⟩ := Subtype.ext e
  have k := v.steps B
  have sm : AtMost M a A := ⟨h.outer,k.2.1.reduce B h.outer h.first.2.1⟩
  obtain ⟨j,l,x,g,y,n⟩ := fresh_in_pool B k.2.2 (sm.up B k.2.1) fm f u
  obtain ⟨Y,Z,q,t,b,d⟩ := h.fresh B v g n (k.2.1.base.self B)
    (fun _ e => k.2.1.next.2.1.1.1 _ k.2.1.next.1 _ e)
  exact ⟨⟨_,q.mem⟩,q.le B h (P.add.refl _) t (locks_id _ _ _),x,g,
    ⟨j,B.transitive v.third.1 l,l,_,B.space.pairing (B.transitive v.third.1 u)
      (B.transitive v.third.1 l),rfl,y⟩,
    _,q.outer,_,q.top,_,q.inner,_,q.thin,q.pieces B,b,fun z _ => d z⟩

structure Reserve (P : Plain M a b c) (G : Set P.full.Conditions) (H : ZFSet.{u}) : Prop where
  mem : H ∈ extension P.full G
  total : ∀ i ∈ c, ∃ x ∈ c, pair i x ∈ H
  disjoint : ∀ i j x, pair i x ∈ H → pair j x ∈ H → i = j
  covers : ∀ i x, pair i x ∈ H → ∃ p ∈ G, CoversTop M a p.val x

include B in
theorem reserve_exists (v : Levels M l a b c t) {G : Set P.full.Conditions} (g : Generic P.full G) :
    ∃ H, Reserve P G H := by
  have k := (v.steps B).2.2.square B
  obtain ⟨F,fm,f⟩ := k.bound
  have cm := v.third.1
  have am := v.first.1
  have cc := B.space.prod cm cm
  have pm := P.full.carrier_mem
  let L := relation (prod c c) P.full.carrier (Recruit M a c F)
  have lm : L ∈ M := B.rel cc pm (by unfold Recruit RowPool CoversTop Pieces; internal_def; exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  obtain ⟨σ,h⟩ := read_set P.full B.axioms cc lm
  let T := val P.full G σ
  have witness {i x} (e : pair i x ∈ T) : RowPool M c F i x ∧ ∃ p ∈ G, CoversTop M a p.val x := by
    obtain ⟨_,p,r,s⟩ := (h.2.2 g _).mp e
    obtain ⟨_,_,_,_,_,_,q,z,t⟩ := rel_mem.mp s
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact ⟨z,p,r,t⟩
  refine ⟨T,reads_mem P.full h,?_,?_,fun _ _ u => (witness u).2⟩
  · intro i u
    have im := B.transitive cm u
    let W := ZFSet.sep (fun p => ∃ x ∈ M, x ∈ c ∧ RowPool M c F i x ∧ CoversTop M a p x) P.full.carrier
    have wm : W ∈ M := B.sep pm (by unfold RowPool CoversTop Pieces; internal_def)
    obtain ⟨q,r,z⟩ := g.meets wm (fun _ e => (mem_sep.mp e).1) (by
      intro p
      obtain ⟨q,t,x,a,f,g⟩ := coverage_dense B v fm f u p
      exact ⟨q,t,mem_sep.mpr ⟨q.property,_,B.transitive cm a,a,f,g⟩⟩)
    obtain ⟨_,x,m,l,d⟩ := mem_sep.mp z
    have y := pair_mem_prod.mpr ⟨u,l⟩
    exact ⟨_,l,(h.2.2 g _).mpr ⟨y,q,r,rel_mem.mpr ⟨y,q.property,_,im,_,m,rfl,d⟩⟩⟩
  intro i j x s l
  obtain ⟨_,_,_,_,_,rfl,y⟩ := (witness s).1
  obtain ⟨_,_,_,_,_,rfl,z⟩ := (witness l).1
  exact (pair_inj.mp (f.2 _ _ _ y z)).1

end IU1634.Internal
