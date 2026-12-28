import NoCircuit1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y b a C D V F σ I f : ZFSet.{u}}

include U in
theorem encode_labels (im : I ∈ M) (hw : omega ∈ M) (ym : Y ∈ M) (cm : C ∈ M) (fm : f ∈ M)
    (c : Injects Y b C) (k : IsFunc Y Y f) :
    ∃ A ∈ M, ∀ i ∈ I, ∀ x y, pair x i ∈ C → pair x y ∈ f →
      ∀ n ∈ omega, pair i n ∈ A ↔ n ∈ y := by
  let A := relation I omega
    (fun i n => ∃ x ∈ Y, ∃ y ∈ Y, pair x i ∈ C ∧ pair x y ∈ f ∧ n ∈ y)
  have w := (two cm fm).cons ym
  have t := (w.cons hw).cons im
  have am : A ∈ M := relation_mem U im hw w (Test.someIn U (parameter t 2).up.up
    (Test.someIn U (parameter t 2).up.up.up
      ((Test.edge U Slot.new.up Slot.new.up.up.up (parameter t 3).up.up.up.up).and
        ((Test.edge U Slot.new.up Slot.new (parameter t 4).up.up.up.up).and
          (Test.mem Slot.new.up.up Slot.new)))))
  refine ⟨_,am,?_⟩
  intro i u x y a b n l
  obtain ⟨j,p⟩ := pair_mem_prod.mp (k.1 b)
  refine ⟨?_,fun h => rel_mem.mpr ⟨u,l,_,j,_,p,a,b,h⟩⟩
  intro q
  obtain ⟨_,_,_,_,_,_,a',b',t⟩ := rel_mem.mp q
  obtain rfl := c.2 _ _ _ a' a
  exact func_single k b' b ▸ t

include U in
theorem first_bit_target {X} (ym : Y ∈ M) (y : ∅ ∈ Y) (o : one ∈ Y) (xm : X ∈ M) :
    ∃ H ∈ M, IsFunc (prod Y Y) Y H ∧
      ∀ z t, pair z t ∈ H → (∅ ∈ t ↔ z ∈ X) := by
  let H := relation (prod Y Y) Y (fun z w => (z ∈ X ∧ w = one) ∨ (z ∉ X ∧ w = ∅))
  have p := U.prod ym ym
  have w := (two (U.down ym o) (U.down ym y)).cons xm
  have t := (w.cons ym).cons p
  have hm : H ∈ M := relation_mem U p ym w
    (((Test.mem Slot.new.up (parameter t 2).up.up).and
      (Test.eq Slot.new (parameter t 3).up.up)).or
     ((Test.mem Slot.new.up (parameter t 2).up.up).not.and
      (Test.eq Slot.new (parameter t 4).up.up)))
  refine ⟨H,hm,⟨fun _ g => (mem_sep.mp g).1,?_⟩,?_⟩
  · intro z u
    by_cases a : z ∈ X
    · exact ⟨_,rel_mem.mpr ⟨u,o,.inl ⟨a,rfl⟩⟩,
        fun _ h => ((rel_mem.mp h).2.2.resolve_right (fun f => f.1 a)).2⟩
    exact ⟨_,rel_mem.mpr ⟨u,y,.inr ⟨a,rfl⟩⟩,
      fun _ h => ((rel_mem.mp h).2.2.resolve_left (fun f => a f.1)).2⟩
  intro z t h
  rcases (rel_mem.mp h).2.2 with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact iff_of_true (mem_singleton.mpr rfl) a
  exact iff_of_false (notMem_empty _) a

include U in
theorem circuit_from_decoder (bm : b ∈ M) (am : a ∈ M) (s : a ⊆ b) (vm : V ∈ M)
    (fm : F ∈ M) (sm : σ ∈ M) (hw : omega ∈ M)
    (p : Pow M omega Y) (size : EqualSize M Y b) (d : UniversalSquare M Y D)
    (code : CodedBit M Y D ∅) :
    SatisfiesCircuit M b a V F σ := by
  have z := U.down hw omega_zero
  have om : one.{u} ∈ M := singleton_in U z
  have zero := (p.2 _).mpr ⟨z,null_sub _⟩
  have o := (p.2 _).mpr ⟨om,fun _ t => (mem_singleton.mp t).symm ▸ omega_zero⟩
  obtain ⟨C,cm,c,onto⟩ := size
  have m := signal_in U bm am vm fm sm om
  have t := transported_in U p.1 bm cm m
  obtain ⟨H,hm,h,k⟩ := first_bit_target U p.1 zero o t
  obtain ⟨f,m,g,n,l,r,e⟩ := d.2.2 H hm h
  obtain ⟨X,xm,x⟩ := encode_labels U bm hw p.1 cm m c l
  obtain ⟨Y',ym,y⟩ := encode_labels U am hw p.1 cm n c r
  obtain ⟨W,wm,L,lm,R,rm,w,_,_,_,a⟩ := code
  refine ⟨_,xm,_,ym,_,wm,_,lm,_,rm,w,?_⟩
  intro i ib j ja
  obtain ⟨u,b,ui⟩ := onto i ib
  obtain ⟨v,b',vj⟩ := onto j (s ja)
  obtain ⟨u',q,_⟩ := l.2 u b
  obtain ⟨v',q',_⟩ := r.2 v b'
  obtain ⟨S,m,_,h',z'⟩ := a u' (pair_mem_prod.mp (l.1 q)).2 v' (pair_mem_prod.mp (r.1 q')).2
  refine ⟨_,m,?_,?_⟩
  · have eq := e u b v b' u' v' q q'
    have target := (transported_eq (X := Signal _ _ V F σ) c.1 ui vj).trans
      (rel_mem.trans ((and_iff_right ib).trans (and_iff_right ja)))
    have q := pair_mem_prod.mpr ⟨b,b'⟩
    obtain ⟨r,p,_⟩ := h.2 _ q
    exact ((z' _ ((eq _).mp p)).trans (k _ r p)).trans target
  intro n k
  rw [h' n k]
  apply not_congr
  apply exists_congr
  intro j'
  apply and_congr_right
  intro a
  simp only [x i ib u u' ui q _ a,y j ja v v' vj q' _ a]

end IU1634.Internal
