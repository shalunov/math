import MixedEval
/-! Pointwise satisfaction for the internal family, including a
concrete copy in the interpreted host. Only internal maps count for
the lower bound. Prime points are constructed below every condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


def filterSet (P : Type u) [Preorder P] : Set (Set (PosetRO P)) :=
  {S | ⊤ ∈ S ∧ ⊥ ∉ S ∧ (∀ a b, a ≤ b → a ∈ S → b ∈ S) ∧
    ∀ a b, a ∈ S → b ∈ S → a ⊓ b ∈ S}

theorem prime_below (ha : a ≠ ⊥) : ∃ W : Point P, W.Prime ∧ W.sees a := by
  have first : Ici a ∈ filterSet P := ⟨(show a ≤ ⊤ from le_top),fun e => ha (bot_unique (show a ≤ ⊥ from e)),
    fun i j st h => (show a ≤ j from le_trans h st),fun i j x y => (show a ≤ i ⊓ j from le_inf x y)⟩
  have chainBound (c : Set (Set B)) (sub : c ⊆ filterSet P)
      (hc : IsChain (· ⊆ ·) c) (hn : c.Nonempty) :
      ∃ ub ∈ filterSet P, ∀ s ∈ c, s ⊆ ub := by
    obtain ⟨s,hs⟩ := hn
    refine ⟨⋃₀ c,⟨mem_sUnion.mpr ⟨s,hs,(sub hs).1⟩,?_,?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · intro h
      obtain ⟨t,ht,hb⟩ := mem_sUnion.mp h
      exact (sub ht).2.1 hb
    · intro x y hxy hx
      obtain ⟨t,ht,hx'⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨t,ht,(sub ht).2.2.1 x y hxy hx'⟩
    · intro x y hx hy
      obtain ⟨t,ht,hx'⟩ := mem_sUnion.mp hx
      obtain ⟨v,hv,hy'⟩ := mem_sUnion.mp hy
      rcases hc.total ht hv with h|h
      · exact mem_sUnion.mpr ⟨v,hv,(sub hv).2.2.2 _ _ (h hx') hy'⟩
      · exact mem_sUnion.mpr ⟨t,ht,(sub ht).2.2.2 _ _ hx' (h hy')⟩
  obtain ⟨S,le,hs,maximal⟩ := zorn_subset_nonempty _ chainBound _ first
  let W : Point P := ⟨(· ∈ S),hs.1,hs.2.1,hs.2.2.1 _ _,hs.2.2.2 _ _⟩
  refine ⟨W,?_,le (show a ≤ a from le_rfl)⟩
  intro x y hxy
  by_cases e : ∃ t ∈ S, t ⊓ x ≤ ⊥
  · obtain ⟨t,ht,h⟩ := e
    refine Or.inr (W.up ?_ (W.meet ht hxy))
    rw [inf_sup_left,bot_unique h,bot_sup_eq]
    exact inf_le_right
  · let T : Set B := {b | ∃ t ∈ S, t ⊓ x ≤ b}
    have good : T ∈ filterSet P :=
      ⟨⟨⊤,hs.1,le_top⟩,e,fun _ _ h ⟨t,ht,he⟩ => ⟨t,ht,he.trans h⟩,
        fun _ _ ⟨t,ht,he⟩ ⟨s,hss,hf⟩ => ⟨t ⊓ s,hs.2.2.2 t s ht hss,
          le_inf ((inf_le_inf inf_le_left le_rfl).trans he)
            ((inf_le_inf inf_le_right le_rfl).trans hf)⟩⟩
    have sub : S ⊆ T := fun b hb => ⟨b,hb,inf_le_left⟩
    exact Or.inl (maximal good sub (show x ∈ T from ⟨⊤,hs.1,inf_le_right⟩))

theorem prime_exists (hp : Nonempty P) : ∃ W : Point P, W.Prime := by
  obtain ⟨p⟩ := hp
  obtain ⟨W,h,_⟩ := prime_below (IU1637.condition_nonzero p)
  exact ⟨W,h⟩

variable {W : Point P} {F : Family r J d}
namespace Model
variable (A : Model W)

/-- Actual internal family entry, with a local name for its map. -/
def Inside (u : Patch P m) (F : Family r J d) (i e : A.Obj) : Prop :=
  ∃ z E : N, A.eval z = i ∧ A.eval E = e ∧ W.sees (u.result F z E)

theorem interpret (prime : W.Prime) {u : Patch P m} {i e : A.Obj} (h : A.Inside u F i e) :
    A.belongs i (A.eval F.domain) ∧
    ∃ U D T H, A.eval u.name = A.ordered U D ∧
      A.link (A.eval F.relation) i (A.ordered T H) ∧ A.Copy m U D T H e := by
  obtain ⟨z,E,rfl,rfl,hz⟩ := h
  obtain ⟨U,D,T,H,h₁,h₂,h₃⟩ := u.targets (F := F) z E
  refine ⟨(A.member _ _).mpr (W.up (u.result_mem z E) hz),
    A.eval U,A.eval D,A.eval T,A.eval H,?_,?_,A.evaluate prime (W.up h₃ hz)⟩
  · rw [A.pairEq]
    exact (A.eq _ _).mpr (W.up h₁ hz)
  · rw [A.pairEq,A.link_eval]
    exact W.up h₂ hz

/-- Guest names range over arbitrary live domains and their mixtures.
An internal witness is required, in addition to its external readback. -/
def Covers (m : Mode r) (F : Family r J d) : Prop :=
  W.sees d ∧ (∀ i, m.accepts true (F.values i).mat (F.idx.live i)) ∧
  ∀ u : Patch P m, W.sees u.extent → ∃ i e U D T H,
    A.Inside u F i e ∧ A.belongs i (A.eval F.domain) ∧
    A.eval u.name = A.ordered U D ∧ A.link (A.eval F.relation) i (A.ordered T H) ∧
    A.Copy m U D T H e

theorem covers_iff (prime : W.Prime) :
    A.Covers m F ↔ Realizes W m F := by
  constructor
  · rintro ⟨hd,hh,h⟩
    refine ⟨hd,hh,?_⟩
    intro u hu
    obtain ⟨_,_,_,_,_,_,⟨z,E,_,_,w⟩,_⟩ := h u hu
    exact ⟨z,E,W.up (u.result_mem z E) w,w⟩
  · rintro ⟨hd,hh,h⟩
    refine ⟨hd,hh,?_⟩
    intro u hu
    obtain ⟨z,E,_,hz⟩ := h u hu
    have inside : A.Inside u F (A.eval z) (A.eval E) := ⟨z,E,rfl,rfl,hz⟩
    obtain ⟨hi,U,D,T,H,hn,hf,copy⟩ := A.interpret prime inside
    exact ⟨_,_,U,D,T,H,inside,hi,hn,hf,copy⟩

def Least (m : Mode r) (t : Cardinal.{u}) : Prop :=
  (∃ (J : Type u) (F : Family r J (⊤ : B)), #J = t ∧
    (∀ i, ⊤ ≤ F.idx.live i) ∧ A.Covers m F) ∧
    ∀ (J : Type u) (a : B) (F : Family r J a), A.Covers m F → t ≤ #J

theorem least {t : Cardinal.{u}} (prime : W.Prime) (h : Realized W m t) :
    A.Least m t := by
  obtain ⟨⟨J,F,e,hf,real⟩,lower⟩ := h
  exact ⟨⟨J,F,e,hf,(A.covers_iff prime).mpr real⟩,fun K a G ok =>
    lower K a G ((A.covers_iff prime).mp ok)⟩
end Model

def SpectrumAt (P : Type u) [Preorder P] (m : Mode r) (t : Cardinal.{u}) : Prop :=
  Result P m t ∧
  (∀ (W : Point P), W.Prime → ∀ A : Model W, A.Least m t) ∧
  ∀ (ground : Set (Set P)) (g : Generic P ground), (∀ a, decisions a ∈ ground) →
    g.point.model.Least m t

theorem spectrumAt {t : Cardinal.{u}} (h : ∀ a : B, a ≠ ⊥ → Exact m a t) :
    SpectrumAt P m t := by
  have r := result_of_exact h
  exact ⟨r,fun W prime A => A.least prime (r.2.1 W),
    fun _ g dec => g.point.model.least (g.prime dec) (r.2.1 _)⟩
end MixedBV.Internal
end
