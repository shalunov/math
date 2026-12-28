import IU1712Products
import IU1772Family
/-! Restricting, composing and representing injections in the public relative space. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

include U in
theorem cutPairs (hx : X ∈ N) (hy : Y ∈ N) {v} (hv : Params N v)
    {d : ZFSet.{u} → ZFSet.{u} → Prop}
    (q : Test (root N v).more.more (fun w => d w.2.1 w.1)) :
    ∃ R ∈ N, R ⊆ prod X Y ∧ ∀ s t, pair s t ∈ R ↔ s ∈ X ∧ t ∈ Y ∧ d s t := by
  obtain ⟨R,hr,r⟩ := select U (U.prod hx hy) hv
    (Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new input.up.up).and q)))
  refine ⟨R,hr,fun e he => ((r e).mp he).1,?_⟩
  intro s t
  rw [r,pair_mem_prod]
  constructor
  · rintro ⟨⟨hs,ht⟩,i,_,j,_,eq,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨hs,ht,h⟩
  · rintro ⟨hs,ht,h⟩
    exact ⟨⟨hs,ht⟩,s,U.down hx hs,t,U.down hy ht,rfl,h⟩

theorem coords (f : IsFunc X Y E) (xy : pair x y ∈ E) : x ∈ X ∧ y ∈ Y :=
  pair_mem_prod.mp (f.1 xy)

theorem maps (f : IsFunc X Y E) (hx : x ∈ X) : ∃ y ∈ Y, pair x y ∈ E := by
  obtain ⟨y,e,_⟩ := f.2 x hx
  exact ⟨y,(coords f e).2,e⟩

theorem matchingOf (f : Injects X Y E) : Code.Match N E := by
  intro i _ j _ k _ l _ ij kl
  constructor
  · rintro rfl
    exact (f.1.2 _ (coords f.1 ij).1).unique ij kl
  · rintro rfl
    exact f.2 _ _ _ ij kl

theorem toInto (h : Below N X Y) : Into N X Y := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf,matchingOf e,fun _ => maps e.1⟩

include U in
theorem trim (hx : X ∈ N) (hy : Y ∈ N) (he : E ∈ N) (e : Code.Match N E)
    (tot : ∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ E) :
    ∃ F ∈ N, Injects X Y F ∧ ∀ x y, pair x y ∈ F ↔ x ∈ X ∧ y ∈ Y ∧ pair x y ∈ E := by
  have hv : Params N (fun _ => E) := fun _ => he
  obtain ⟨R,hr,sub,r⟩ := cutPairs U hx hy hv (d := fun i j => pair i j ∈ E)
    (Test.edge U Slot.new.up Slot.new (parameter hv 0).up.up)
  refine ⟨R,hr,⟨⟨sub,?_⟩,?_⟩,r⟩
  · intro i hi
    obtain ⟨j,hj,k⟩ := tot i hi
    refine ⟨j,(r _ _).mpr ⟨hi,hj,k⟩,?_⟩
    intro z hz
    obtain ⟨_,hz',iz⟩ := (r _ _).mp hz
    exact (e _ (U.down hx hi) _ (U.down hy hz') _ (U.down hx hi) _ (U.down hy hj) iz k).mp rfl
  · intro i j t it jt
    obtain ⟨hi,ht,k⟩ := (r _ _).mp it
    obtain ⟨hj,_,l⟩ := (r _ _).mp jt
    exact (e _ (U.down hx hi) _ (U.down hy ht) _ (U.down hx hj) _ (U.down hy ht) k l).mpr rfl

include U in
theorem toBelow (hx : X ∈ N) (hy : Y ∈ N) (h : Into N X Y) : Below N X Y := by
  obtain ⟨E,he,e,k⟩ := h
  obtain ⟨F,hf,f,_⟩ := trim U hx hy he e k
  exact ⟨F,hf,f⟩

include U in
theorem diagonal (hx : X ∈ N) : EqualSize N X X := by
  have hv : Params N (fun _ => X) := fun _ => hx
  obtain ⟨F,hf,sub,r⟩ := cutPairs U hx hx hv (d := Eq) (Test.eq Slot.new.up Slot.new)
  refine ⟨F,hf,⟨⟨sub,?_⟩,?_⟩,fun i hi => ⟨i,hi,(r _ _).mpr ⟨hi,hi,rfl⟩⟩⟩
  · exact fun i hi => ⟨i,(r _ _).mpr ⟨hi,hi,rfl⟩,fun _ k => ((r _ _).mp k).2.2.symm⟩
  · exact fun _ _ _ k l => ((r _ _).mp k).2.2.trans ((r _ _).mp l).2.2.symm

theorem subBelow (h : EqualSize N X X) (sub : X ⊆ Y) : Below N X Y := by
  obtain ⟨F,hf,⟨⟨s,t⟩,e⟩,_⟩ := h
  refine ⟨F,hf,⟨?_,t⟩,e⟩
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp (s hz)
  exact pair_mem_prod.mpr ⟨hi,sub hj⟩

include U in
theorem composite (hx : X ∈ N) (hy : Y ∈ N) (hz : Z ∈ N)
    (he : E ∈ N) (hf : F ∈ N) (e : Code.Match N E) (f : Code.Match N F) :
    ∃ R ∈ N, Code.Match N R ∧
      ∀ a b, pair a b ∈ R ↔ a ∈ X ∧ b ∈ Z ∧ ∃ t ∈ Y, pair a t ∈ E ∧ pair t b ∈ F := by
  have hv := (two he hf).cons hy
  obtain ⟨R,hr,_,r⟩ := cutPairs U hx hz hv
    (d := fun i j => ∃ t ∈ Y, pair i t ∈ E ∧ pair t j ∈ F)
    (Test.someIn U (parameter hv 0).up.up
      ((Test.edge U Slot.new.up.up Slot.new (parameter hv 1).up.up.up).and
        (Test.edge U Slot.new Slot.new.up (parameter hv 2).up.up.up)))
  refine ⟨R,hr,?_,r⟩
  intro i hi j hj k hk t ht ij kt
  obtain ⟨_,_,a,ha,ia,aj⟩ := (r _ _).mp ij
  obtain ⟨_,_,b,hb,kb,bt⟩ := (r _ _).mp kt
  exact (e _ hi _ (U.down hy ha) _ hk _ (U.down hy hb) ia kb).trans
    (f _ (U.down hy ha) _ hj _ (U.down hy hb) _ ht aj bt)

include U in
theorem chain (hx : X ∈ N) (hy : Y ∈ N) (hz : Z ∈ N)
    (e : Below N X Y) (f : Below N Y Z) : Below N X Z := by
  obtain ⟨E,he,k,a⟩ := toInto e
  obtain ⟨F,hf,l,b⟩ := toInto f
  obtain ⟨R,hr,r,h⟩ := composite U hx hy hz he hf k l
  apply toBelow U hx hz
  refine ⟨R,hr,r,?_⟩
  intro i hi
  obtain ⟨j,hj,ij⟩ := a i hi
  obtain ⟨t,ht,jt⟩ := b j hj
  exact ⟨t,ht,(h _ _).mpr ⟨hi,ht,j,hj,ij,jt⟩⟩

end IU1712.Join
end
