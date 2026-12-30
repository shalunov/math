import B2InsideLiteral
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem SharpActualInnerZF.envelope (h : SharpActualInnerZF V I) (u : I U) (w : I W) :
    ∃ D, I D ∧ ∀ i j, V.mem i U → V.mem j W → V.mem (V.ordered i j) D := by
  let A := V.sUnion (V.pair U W)
  have a := h.union _ (h.pair _ _ u w)
  obtain ⟨K,ik,t⟩ := h.power A a
  obtain ⟨D,d,q⟩ := h.power K ik
  have pair {x y} (ix : I x) (iy : I y) (m : V.mem x A) (n : V.mem y A) :
      V.mem (V.pair x y) K := by
    apply (t _).mpr
    refine ⟨h.pair _ _ ix iy,?_⟩
    intro z a
    rcases (V.laws.pair_spec _ _ _).mp a with rfl|rfl
    · exact m
    exact n
  refine ⟨D,d,?_⟩
  intro i j l r
  have m := h.transitive _ _ u l
  have n := h.transitive _ _ w r
  have ia : V.mem i A :=
    (V.laws.union_spec _ _).mpr ⟨U,(V.laws.pair_spec _ _ _).mpr (.inl rfl),l⟩
  have ja : V.mem j A :=
    (V.laws.union_spec _ _).mpr ⟨W,(V.laws.pair_spec _ _ _).mpr (.inr rfl),r⟩
  refine (q _).mpr ⟨h.ordered m n,?_⟩
  intro z b
  rcases (V.laws.pair_spec _ _ _).mp b with rfl|rfl
  · exact pair m m ia ia
  exact pair m n ia ja

theorem SharpActualInnerZF.product (h : SharpActualInnerZF V I) (u : I U) (w : I W) :
    ∃ D, I D ∧ V.Product U W D := by
  obtain ⟨E,k,a⟩ := h.envelope u w
  have d : insideDef V I U (fun s =>
      ∃ i, V.mem i (s 1) ∧ ∃ j, V.mem j (s 2) ∧ s 0 = V.ordered i j) := by
    apply insideDef.someMem h
    apply insideDef.someMem h
    exact insideDef.ordered h _ 2 1 0
  obtain ⟨D,t,q⟩ := d.cut (s := push U (V.env W)) h u k (inner_push (fun _ => w) u)
  refine ⟨D,t,fun z => (q _).trans ?_⟩
  exact ⟨fun ⟨_,i,m,j,n,e⟩ => ⟨i,j,m,n,e⟩,fun ⟨i,j,m,n,e⟩ =>
    ⟨e.symm ▸ a _ _ m n,i,m,j,n,e⟩⟩

theorem SharpActualInnerZF.addOne (h : SharpActualInnerZF V I) (u : I U) (w : I W) :
    ∃ D, I D ∧ ∀ z, V.mem z D ↔ V.mem z U ∨ z = W := by
  refine ⟨_,h.union _ (h.pair _ _ u (h.pair _ _ w w)),?_⟩
  intro z
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨b,i,j⟩
    rcases (V.laws.pair_spec _ _ _).mp i with rfl|rfl
    · exact .inl j
    exact .inr (((V.laws.pair_spec _ _ _).mp j).elim id id)
  rintro (i|rfl)
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),i⟩
  exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
