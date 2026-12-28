import ColorTags1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t F C T H i j x y z : ZFSet.{u}}

structure RealPalette (b C : ZFSet.{u}) : Prop where
  total : ∀ i ∈ b, ∀ z ∈ b, Within i z → ∃ x, pair (pair i z) x ∈ C
  small : ∀ {i z x}, pair (pair i z) x ∈ C → x ⊆ omega
  func : ∀ {i z x y}, pair (pair i z) x ∈ C → pair (pair i z) y ∈ C → x = y
  inj : ∀ {i j z x}, pair (pair i z) x ∈ C → pair (pair i j) x ∈ C → z = j

variable (B : Ground M l)
include B in
theorem real_palette (v : Levels M l a b c t) : ∃ C ∈ M, RealPalette b C := by
  obtain ⟨F,h⟩ := (v.steps B).2.1.charts B
  obtain ⟨Y,m,u,E,em,e,o⟩ := v.first.2.2
  have fm := h.mem
  let C := relation (prod b b) Y (fun p y => ∃ i ∈ M, ∃ z ∈ M,
    p = pair i z ∧ ∃ n ∈ M, Loc M F i z n ∧ pair y n ∈ E)
  have cm : C ∈ M := B.rel (B.space.prod h.high h.high) m (by unfold Loc; internal_def)
  have loc {i z x} (s : pair (pair i z) x ∈ C) : ∃ n, Loc M F i z n ∧ pair x n ∈ E := by
    obtain ⟨_,_,_,_,_,_,eq,_,_,k,l⟩ := rel_mem.mp s
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨_,k,l⟩
  refine ⟨C,cm,?_,?_,?_,?_⟩
  · intro i j z l k
    obtain ⟨n,w,y⟩ := h.covers _ j _ l k
    obtain ⟨x,t,p⟩ := o _ w
    exact ⟨x,rel_mem.mpr ⟨pair_mem_prod.mpr ⟨j,l⟩,t,_,B.transitive h.high j,_,
      B.transitive h.high l,rfl,_,B.transitive h.low w,y,p⟩⟩
  · intro i z x l
    have s := (rel_mem.mp l).2.1
    exact (u _ (B.transitive m s)).mp s
  · intro i z x y l r
    obtain ⟨_,g,p⟩ := loc l
    obtain ⟨_,d,q⟩ := loc r
    exact e.2 _ _ _ p (h.unique d g ▸ q)
  intro i j z x l r
  obtain ⟨_,g,p⟩ := loc l
  obtain ⟨_,d,q⟩ := loc r
  exact h.reflect g (func_single e.1 q p ▸ d)

variable (U : Space M)
include U in
theorem pair_inside (cm : C ∈ M) (p : pair x y ∈ C) : x ∈ M ∧ y ∈ M := by
  have h := U.down (U.down cm p) (mem_pair.mpr (.inr rfl))
  exact ⟨U.down h (mem_pair.mpr (.inl rfl)),U.down h (mem_pair.mpr (.inr rfl))⟩

def GuestColor (b T H C p r : ZFSet.{u}) :=
  ∃ i ∈ b, ∃ j ∈ b, p = pair i j ∧ ∃ x ∈ b, ∃ y ∈ b, pair i x ∈ T ∧ pair j y ∈ T ∧
    ∃ z ∈ b, pair p z ∈ H ∧ ∃ t ∈ b, TopTag x y t ∧ pair (pair t z) r ∈ C

include U in
theorem color_graph (bm : b ∈ M) (cm : C ∈ M) (tm : T ∈ M) (hm : H ∈ M)
    (om : omega ∈ M) (h : IsFunc (prod b b) b H) (tag : Tagging b H T)
    (o : OrdinalSet b) (c : RealPalette b C) :
    ∃ Y, Pow M omega Y ∧ ∃ W ∈ M, IsFunc (prod b b) Y W ∧
      ∀ i j x y t z r, pair i x ∈ T → pair j y ∈ T → TopTag x y t →
        pair (pair i j) z ∈ H → pair (pair i j) r ∈ W → pair (pair t z) r ∈ C := by
  obtain ⟨Y,v⟩ := U.power om
  let W := relation (prod b b) Y (GuestColor b T H C)
  have p := U.prod bm bm
  have w := (two tm hm).cons cm
  have a := ((w.cons bm).cons v.1).cons p
  have wm : W ∈ M := relation_mem U p v.1 (w.cons bm) (by unfold GuestColor TopTag Within; space_def U a)
  have e (i j x y t z r) (l : pair i x ∈ T) (k : pair j y ∈ T) (u : TopTag x y t)
      (a : pair (pair i j) z ∈ H) (b : pair (pair i j) r ∈ W) : pair (pair t z) r ∈ C := by
    obtain ⟨_,_,_,_,_,_,eq,_,_,_,_,l',k',_,_,a',_,_,u',g⟩ := rel_mem.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := func_single tag.1 l l'
    obtain rfl := func_single tag.1 k k'
    obtain rfl := func_single h a a'
    exact tag_unique u' u ▸ g
  refine ⟨Y,v,W,wm,⟨fun _ l => (mem_sep.mp l).1,?_⟩,e⟩
  intro p l
  obtain ⟨i,a,j,d,rfl⟩ := mem_prod.mp l
  obtain ⟨x,t,_⟩ := tag.1.2 _ a
  obtain ⟨y,r,_⟩ := tag.1.2 _ d
  obtain ⟨z,s,_⟩ := h.2 _ l
  have xv := (pair_mem_prod.mp (tag.1.1 t)).2
  have yv := (pair_mem_prod.mp (tag.1.1 r)).2
  have zv := (pair_mem_prod.mp (h.1 s)).2
  obtain ⟨g,n,m⟩ := top_tag o xv yv
  obtain ⟨u,k⟩ := c.total _ n _ zv (tag.2 _ _ _ _ _ _ t r m s)
  have um := (pair_inside U cm k).2
  exact ⟨_,rel_mem.mpr ⟨l,(v.2 _).mpr ⟨um,c.small k⟩,_,a,_,d,rfl,_,xv,_,yv,t,r,
    _,zv,s,_,n,m,k⟩,fun _ b => c.func (e _ _ _ _ _ _ _ t r m s b) k⟩

end IU1634.Internal
