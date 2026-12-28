import IU1772AlgebraUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem tagged (W : Space N) (nm : n ∈ N) (xm : X ∈ N)
    (jm : J ∈ N) (sq : Injects (prod n n) n J)
    (ln : l ∈ n) (b : Below N X n) :
    ∃ F ∈ N, Injects X n F ∧
      ∀ x i, pair x i ∈ F → ∃ j, pair (pair l j) i ∈ J := by
  obtain ⟨f,fm,h⟩ := b
  let F := pairSep (fun x i => ∃ j ∈ n, pair x j ∈ f ∧ pair (pair l j) i ∈ J) X n
  have w := ((two jm (W.down nm ln)).cons fm).cons nm
  have m : F ∈ N := relation W xm nm w _
    (Test.someIn W (parameter w 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter w 1).up.up.up).and
        (doubleEdge W (parameter w 3).up.up.up Slot.new Slot.new.up (parameter w 2).up.up.up)))
  refine ⟨F,m,⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x a
    obtain ⟨j,l',u⟩ := h.1.2 _ a
    have jn := (pair_mem_prod.mp (h.1.1 l')).2
    obtain ⟨i,k,r⟩ := sq.1.2 _ (pair_mem_prod.mpr ⟨ln,jn⟩)
    refine ⟨i,rel_pair.mpr ⟨a,(pair_mem_prod.mp (sq.1.1 k)).2,j,jn,l',k⟩,?_⟩
    intro y g
    obtain ⟨j',_,f',k'⟩ := (rel_pair.mp g).2.2
    exact r y (u _ f' ▸ k')
  · intro x y i g k
    obtain ⟨j,_,u,w⟩ := (rel_pair.mp g).2.2
    obtain ⟨j',_,u',w'⟩ := (rel_pair.mp k).2.2
    exact h.2 _ _ _ u (((pair_inj.mp (sq.2 _ _ _ w' w)).2) ▸ u')
  intro _ _ a
  obtain ⟨j,_,_,b⟩ := (rel_pair.mp a).2.2
  exact ⟨j,b⟩

theorem keys (W : Space N) (nm : n ∈ N) (xm : X ∈ N) (rm : R ∈ N)
    (sq : Below N (prod n n) n) (a : Below N X n) (b : Below N R n)
    (dn : D ∈ n) (jn : j ∈ n) (ne : D ≠ j) :
    ∃ F ∈ N, ∃ K ∈ N, Injects X n F ∧ Injects (prod R (prod n n)) n K ∧ SeparateKeys F K := by
  have p := W.prod nm nm
  have t := compose_injections W (W.prod rm p) p nm (times W rm nm p nm b sq) sq
  obtain ⟨J,jm,u⟩ := sq
  obtain ⟨F,fm,f,l⟩ := tagged W nm xm jm u dn a
  obtain ⟨K,km,k,r⟩ := tagged W nm (W.prod rm p) jm u jn t
  refine ⟨F,fm,K,km,f,k,?_⟩
  intro x y i g h
  obtain ⟨_,c⟩ := l _ _ g
  obtain ⟨_,d⟩ := r _ _ h
  exact ne (pair_inj.mp (u.2 _ _ _ c d)).1

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
