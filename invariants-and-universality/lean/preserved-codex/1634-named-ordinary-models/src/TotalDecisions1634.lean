import TopFusion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t I X Y σ H : ZFSet.{u}} {R : InternalForcing M}
  {G : Set R.Conditions}

def Available (M C O H p x : ZFSet.{u}) :=
  ∃ q ∈ M, q ∈ C ∧ pair q p ∈ O ∧ ∃ y ∈ M, Reports M H q x y

def DecidesAll (R : InternalForcing M) (X H : ZFSet.{u}) (p : R.Conditions) :=
  ∀ q : R.Conditions, R.le q p → ∀ x ∈ X,
    ∃ r : R.Conditions, R.le r q ∧ ∃ y, Positive R H r x y

include B in
theorem Reading.total (h : Reading R X Y σ H) (g : Generic R G)
    (f : IsFunc X Y (val R G σ)) : ∃ p ∈ G, DecidesAll R X H p := by
  have xm := h.left
  have m := h.mem
  have o := R.order_mem
  have c := R.carrier_mem
  let W := ZFSet.sep (fun p => ∃ x ∈ M, x ∈ X ∧ ¬ Available M R.carrier R.orderCode H p x)
    R.carrier
  have wm : W ∈ M := B.sep c (by unfold Available Reports; internal_def)
  obtain ⟨p,a,l⟩ := ground_avoid B g wm (by
    intro p t w
    obtain ⟨_,x,im,u,n⟩ := mem_sep.mp w
    obtain ⟨y,k,_⟩ := f.2 x u
    have e := (pair_mem_prod.mp (f.1 k)).2
    obtain ⟨q,i,d⟩ := (h.read B g u e).mp k
    obtain ⟨r,_,j,b⟩ := g.directed t i
    have ym := B.transitive h.right e
    exact n ⟨_,R.down c r.property,r.property,j,y,ym,_,B.space.pairing im ym,rfl,h.down B b d⟩)
  refine ⟨p,a,?_⟩
  intro q e x u
  have d : Available M R.carrier R.orderCode H q.val x := by
    by_contra no
    exact l q e (mem_sep.mpr ⟨q.property,x,B.transitive xm u,u,no⟩)
  obtain ⟨r,_,v,k,y,_,_,_,rfl,i⟩ := d
  exact ⟨⟨r,v⟩,k,y,i⟩

variable {P : Plain M a b c}

def topRowTest {A : Type (u+1)} {e : Env M A} {p x : A → ZFSet.{u}} (u : Space M)
    (h : Slot e p) (k : Slot e x) : Test e (fun w => TopRow M (p w) (x w)) :=
  Test.ex (Test.ex (Test.ex ((Test.pairIs u Slot.new.up.up Slot.new.up h.up.up.up).and
    (Test.pairIs u k.up.up.up Slot.new Slot.new.up))))

include B in
theorem top_decisions (v : Levels M l a b c t) (h : Reading P.full b I σ H)
    (p : P.full.Conditions) (k : DecidesAll P.full b H p) :
    ∃ D ∈ M, D ⊆ P.full.carrier ∧ (∀ x ∈ D, Normal M x) ∧ ComparableTops M b D ∧
      (∀ x : P.full.Conditions, x.val ∈ D → P.full.le x p) ∧
      ∀ i ∈ b, ∃ x : P.full.Conditions, x.val ∈ D ∧ ∃ y ∈ I, Positive P.full H x i y := by
  have bm := v.second.1
  have cm := P.full.carrier_mem
  have pm := P.full.down cm p.property
  have om := P.full.order_mem
  have hm := h.mem
  let X := ZFSet.sep (fun x => Normal M x ∧ pair x p.val ∈ P.full.orderCode) P.full.carrier
  have xm : X ∈ M := B.sep cm (by unfold Normal Pieces; internal_def)
  have sx : X ⊆ P.full.carrier := fun _ t => (mem_sep.mp t).1
  have u := (v.steps B).2.2
  have rx := Ranked.subset B ((u.square B).rank cm (plain_size B v P).2) xm sx
  let O := relation X X (TopBelow M b)
  let F := relation b X (fun i x => ∃ y ∈ M, Reports M H x i y)
  have o : O ∈ M := by
    have w := two bm bm
    have t := (w.cons xm).cons xm
    exact relation_mem B.space xm xm w (Test.ex (Test.ex
      ((topRowTest B.space Slot.new.up.up.up Slot.new.up).and
        ((topRowTest B.space Slot.new.up.up Slot.new).and
          (rowLeTest B.space (parameter t 2).up.up.up.up Slot.new.up Slot.new)))))
  have f : F ∈ M := B.rel bm xm (by unfold Reports; internal_def)
  have rf (x) (a : x ∈ X) : pair x x ∈ O :=
    rel_mem.mpr ⟨a,a,top_mono B ⟨_,sx a⟩ ⟨_,sx a⟩ (P.full.refl _)⟩
  have comp {Z} (d : LinearOn O Z) : ComparableTops M b Z := fun x a y t =>
    (d x a y t).imp (fun m => (rel_mem.mp m).2.2) (fun m => (rel_mem.mp m).2.2)
  obtain ⟨D,dm,s,d,t⟩ := chain_schedule B (v.steps B).2.1 rx o f rf (by
    intro Z zm j l n i e
    obtain ⟨q,a,r⟩ := top_fusion B v p ⟨zm,n⟩ (fun _ e => sx (j e)) (comp l)
      (fun _ u => top_mono B ⟨_,sx (j u)⟩ p (mem_sep.mp (j u)).2.2)
    obtain ⟨w,g,y,h'⟩ := k q a i e
    obtain ⟨z,c,j'⟩ := normal_dense B v w
    have l := P.full.trans (p := z) (q := w) (r := q) c g
    have b := P.full.trans (p := z) (q := q) (r := p) l a
    have xz : z.val ∈ X := mem_sep.mpr ⟨z.property,j',b⟩
    have ym := B.transitive h.right ((h.lookup _ _ _).mp h').2.1
    exact ⟨_,xz,rel_mem.mpr ⟨e,xz,y,ym,_,B.space.pairing (B.transitive bm e) ym,rfl,h.down B c h'⟩,
      fun _ u => rel_mem.mpr ⟨xz,j u,(top_mono B z q l).trans (r _ u)⟩⟩)
  refine ⟨D,dm,fun _ u => sx (s u),fun _ u => (mem_sep.mp (s u)).2.1,comp d,
    fun _ u => (mem_sep.mp (s u)).2.2,?_⟩
  intro i e
  obtain ⟨x,m,r⟩ := t i e
  obtain ⟨_,_,y,_,_,_,rfl,z⟩ := rel_mem.mp r
  exact ⟨⟨_,sx (s m)⟩,m,y,((h.lookup ⟨_,sx (s m)⟩ i y).mp z).2.1,z⟩

end IU1634.Internal
