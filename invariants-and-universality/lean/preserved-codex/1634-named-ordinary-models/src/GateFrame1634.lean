import CircuitCatalog1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

def catalog (V T : ZFSet.{u}) := prod V (prod V (prod V T))

structure GateFrame (M a b Y : ZFSet.{u}) where
  V : ZFSet.{u}
  T : ZFSet.{u}
  ptr : ZFSet.{u}
  wm : omega ∈ M
  am : a ∈ M
  zero : ∅ ∈ a
  bm : b ∈ M
  ord : OrdinalSet b
  pow : Pow M omega Y
  mat : Pow M grid V
  ranks : Sequences M omega a T
  codes : Below M (catalog V T) b
  limit : GridBound M a
  pm : ptr ∈ M
  addr : Injects grid omega ptr
  reserved : ∀ x, pair x ∅ ∉ ptr

theorem reserve_root (B : Ground M l) :
    ∃ P ∈ M, Injects grid omega P ∧ ∀ x, pair x ∅ ∉ P := by
  obtain ⟨S,sm,s⟩ := B.steps
  obtain ⟨F,fm,h⟩ := B.grid_small
  let P := relation grid omega (fun x y => ∃ z ∈ M, pair x z ∈ F ∧ pair z y ∈ S)
  have g := B.space.prod B.nat B.nat
  have pm : P ∈ M := B.rel g B.nat (by internal_def)
  refine ⟨_,pm,⟨⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩,?_⟩
  · intro x i
    obtain ⟨z,m,_⟩ := h.1.2 _ i
    have w := (pair_mem_prod.mp (h.1.1 m)).2
    have t : insert z z ∈ omega := by
      obtain ⟨n,rfl⟩ := numbered w
      exact number_mem (n+1)
    refine ⟨_,rel_mem.mpr ⟨i,t,_,B.transitive B.nat w,m,(s _ _).mpr ⟨w,rfl⟩⟩,?_⟩
    intro y j
    obtain ⟨_,_,_,_,u,e⟩ := rel_mem.mp j
    obtain rfl := func_single h.1 m u
    exact ((s _ _).mp e).2
  · intro _ _ _ m n
    obtain ⟨_,_,_,_,l,e⟩ := rel_mem.mp m
    obtain ⟨_,_,_,_,r,k⟩ := rel_mem.mp n
    obtain rfl := step_inj (((s _ _).mp e).2.symm.trans ((s _ _).mp k).2)
    exact h.2 _ _ _ l r
  intro x m
  obtain ⟨_,_,z,_,_,e⟩ := rel_mem.mp m
  exact notMem_empty _ (((s _ _).mp e).2.symm ▸ mem_insert z z)

theorem frame_exists (B : Ground M l) {t N} (v : Levels M l a b c t) (U : Space N)
    (inc : M ⊆ N) (dis : DisplayLow N a b c) (y : Pow N omega Y) :
    Nonempty (GateFrame N a b Y) := by
  obtain ⟨G,gm,g⟩ := B.grid_small
  obtain ⟨P,pm,p,n⟩ := reserve_root B
  obtain ⟨R,rm,r⟩ := stream_code B
  obtain ⟨F,h⟩ := (v.steps B).1.charts B
  obtain ⟨L,lm,f,_⟩ := equal_pow dis.2.2.2.1 y U
  have am := inc v.first.1
  have bm := inc v.second.1
  have wm := inc B.nat
  have o := dis.2.1.2.1.1
  have grid' : Below N grid omega := ⟨_,inc gm,g⟩
  obtain ⟨Z,z,sz⟩ := sequences_in_continuum U wm bm o dis.2.2.2.1 grid'
  obtain ⟨T,t'⟩ := U.sequences wm am
  have eq : relation T Z Eq ∈ N := by
    have w := two wm wm
    exact relation_mem U t'.1 z.1 w (Test.eq Slot.new.up Slot.new)
  have l : Below N T b := by
    refine least_index U t'.1 z.1 bm o sz eq ?_ ?_
    · intro x i
      obtain ⟨m,l,k⟩ := (t'.2 _).mp i
      refine ⟨x,?_,rel_mem.mpr ⟨i,?_,rfl⟩⟩ <;> apply (z.2 _).mpr <;> refine ⟨m,?_,k⟩ <;>
        intro e j <;> obtain ⟨_,u,_,w,rfl⟩ := mem_prod.mp (l j) <;>
        exact pair_mem_prod.mpr ⟨u,o.1 _ dis.2.1.1 _ w⟩
    exact fun _ _ _ m n => (rel_mem.mp m).2.2.trans (rel_mem.mp n).2.2.symm
  obtain ⟨V,u⟩ := U.power (U.prod wm wm)
  have sv := catalog_matrices U wm bm o y ⟨_,lm,f⟩ grid' u
  obtain ⟨K,km,q⟩ := (v.steps B).2.2.base.bound
  have f {X} (m : X ∈ N) (b' : Below N X b) : Below N (prod V X) b :=
    catalog_pair U u.1 m bm o ⟨_,inc km,q⟩ sv b'
  exact ⟨⟨V,T,P,wm,am,dis.1.2.1.1.1 _ dis.1.1 _ omega_zero,bm,o,y,u,t',f
    (U.prod u.1 (U.prod u.1 t'.1)) (f (U.prod u.1 t'.1) (f t'.1 l)),
    grid_bound U dis.1 (h.lift B.space inc) ⟨_,inc rm,r⟩ B.natInfinite.1.1,inc pm,p,n⟩⟩

end IU1634.Internal
