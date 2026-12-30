import NeemanWitnesses
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {κ Λ F K s n C i A D : M.obj}

/-- Finite powers are decoded as actual finite graphs, including the
unique empty graph at arity zero. K has keys (arity, set of graphs). -/
def PrefixIn (M : ZFCModel.{0}) (D f n A : M.obj) :=
  ∃ t, M.Map t n D ∧ M.sub t f ∧ M.mem t A

def LastTwo (M : ZFCModel.{0}) (D i S A : M.obj) :=
  ∀ t, M.mem t A ↔ M.Map t (M.succ (M.succ i)) D ∧
    ∃ x y, M.atPair t (M.succ i) x ∧ M.atPair t i y ∧ M.atPair S x y

/-- Only the full levels of arities zero and one and the indicated
binary cylinders of the decoded extender are required here. -/
structure Cylinders (M : ZFCModel.{0}) (κ Λ F K : M.obj) : Prop where
  base : ∀ n A, M.mem n M.omega → (¬ ∃ i, M.mem i M.omega ∧ n = M.succ (M.succ i)) →
    codes M n κ A → ∃ B, M.atPair K (M.ordered n A) B ∧ codes M n Λ B
  step : ∀ i S C A, M.mem i M.omega → M.atPair F S C → LastTwo M κ i S A →
    ∃ B, M.atPair K (M.ordered (M.succ (M.succ i)) A) B ∧ LastTwo M Λ i C B

/-- Neeman Definition 1.2(5), in the tuple presentation. The two
sequences and both fibres range over the ambient interpreted universe. -/
def CountablyComplete (M : ZFCModel.{0}) (κ Λ K : M.obj) :=
  ∀ C u l, M.Map u M.omega C → M.Map l M.omega Λ →
    (∀ n, M.mem n M.omega → ∃ B, M.atPair K (M.ordered n (M.app u n)) B ∧ PrefixIn M Λ l n B) →
    ∃ v, M.Map v M.omega κ ∧ ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n)

def Pattern (M : ZFCModel.{0}) (κ s n A : M.obj) :=
  ∀ t, M.mem t A ↔ M.Map t n κ ∧
    ∀ i, M.mem i M.omega → ∀ j, j = M.succ i → n = M.succ j →
      ∃ S x y, M.atPair s i S ∧ M.atPair t j x ∧ M.atPair t i y ∧ M.atPair S x y

theorem pattern_sequence (M : ZFCModel.{0}) (κ s : M.obj) :
    ∃ C u, M.Map u M.omega C ∧ ∀ n, M.mem n M.omega → Pattern M κ s n (M.app u n) := by
  obtain ⟨P,p⟩ := M.cartesian M.omega κ
  obtain ⟨R,r⟩ := M.relate M.omega (M.power (M.power P)) (push κ (push s (M.env M.omega)))
    (fun z => ∀ t, M.mem t (z 1) ↔ M.Map t (z 0) (z 2) ∧
      ∀ i, M.mem i (z 4) → ∀ j, j = M.succ i → z 0 = M.succ j →
        ∃ S x y, M.atPair (z 3) i S ∧ M.atPair t j x ∧ M.atPair t i y ∧ M.atPair S x y)
    (by sets16410)
  change M.Rel M.omega (M.power (M.power P)) R (Pattern M κ s) at r
  obtain ⟨u,m,k⟩ := select r (by
    intro n nw
    obtain ⟨A,a⟩ := M.cut (M.power P) (push n (push κ (push s (M.env M.omega))))
      (fun z => M.Map (z 0) (z 1) (z 2) ∧
        ∀ i, M.mem i (z 4) → ∀ j, j = M.succ i → z 1 = M.succ j →
          ∃ S x y, M.atPair (z 3) i S ∧ M.atPair (z 0) j x ∧
            M.atPair (z 0) i y ∧ M.atPair S x y) (by sets16410)
    change ∀ t, M.mem t A ↔ M.mem t (M.power P) ∧ M.Map t n κ ∧
      ∀ i, M.mem i M.omega → ∀ j, j = M.succ i → n = M.succ j →
        ∃ S x y, M.atPair s i S ∧ M.atPair t j x ∧ M.atPair t i y ∧ M.atPair S x y at a
    refine ⟨A,(M.laws.power_spec _ _).mpr (fun _ e => ((a _).mp e).1),fun t =>
      (a _).trans ⟨And.right,fun w => ⟨(M.laws.power_spec _ _).mpr ?_,w⟩⟩⟩
    intro z zt
    obtain ⟨i,k,rfl⟩ := w.1.1 _ zt
    exact (p _).mpr ⟨_,_,M.omega_ord.1 _ nw _ k,(w.1.2 _ k).1,rfl⟩)
  exact ⟨_,_,m,k⟩

theorem Pattern.last (a : Pattern M κ s (M.succ (M.succ i)) A) (m : M.Map s M.omega C)
    (iw : M.mem i M.omega) : LastTwo M κ i (M.app s i) A := by
  intro t
  rw [a]
  refine and_congr Iff.rfl ⟨fun z => ?_,?_⟩
  · obtain ⟨S,x,y,b,k,l,u⟩ := z i iw _ rfl rfl
    exact ⟨x,y,k,l,(map_at m b).symm ▸ u⟩
  rintro ⟨x,y,u,v,w⟩ j jw _ rfl e
  have ij := M.succ_inj iw jw (M.succ_inj (M.laws.infinity.1.2 _ iw) (M.laws.infinity.1.2 _ jw) e)
  subst j
  exact ⟨_,_,_,(m.2 _ iw).2,u,v,w⟩

end IU13B1.Neeman
