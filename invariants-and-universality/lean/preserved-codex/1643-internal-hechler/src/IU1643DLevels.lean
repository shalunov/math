import IU1643DIndexed
import IU1643DDomination

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}

def sizeAt (M : Set V) (α : Type) := axis M (encode α)
def lower (M : Set V) (n : ℕ) := sizeAt M (L n)

def EmbedsIn (W X Y : V) := ∃ f ∈ W, Injection X Y f
def NoSurj (W X Y : V) := ∀ f ∈ W, BMap X Y f → ∃ y ∈ Y, ∀ x ∈ X, ZFSet.pair x y ∉ f

open IUActualGroundForcing.Membership in
def embForm := embeds (bound 0) (bound 1) 2

theorem embeds_in (g : Ground D M G) {W : V} (incl : world g ⊆ W) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) (h : x.card ≤ y.card) :
    EmbedsIn W (πM M x) (πM M y) := by
  have t := transfer g embForm (l := [y,x]) (by simp [elem,hx,hy])
  have e : ambient [y,x] embForm := card_injection h
  have w : EmbedsIn (world g) (πM M x) (πM M y) := t.mpr e
  obtain ⟨f,hf,r⟩ := w
  exact ⟨_,incl hf,r⟩

theorem size_in (g : Ground D M G) {W : V} (incl : world g ⊆ W) {α β : Type}
    (hx : imageV α ∈ M) (hy : imageV β ∈ M) (h : #α ≤ #β) :
    EmbedsIn W (sizeAt M α) (sizeAt M β) :=
  embeds_in g incl hx hy ((carrier_card (encode α)).le.trans (h.trans (carrier_card (encode β)).ge))

theorem no_surj (g : Ground D M G) {W : V} (sub : W ⊆ extensionM g)
    (e : ExtensionCardinals g) (n : ℕ) : NoSurj W (lower M n) (lower M (n+1)) := by
  intro f hf h
  have move (x : L n) (hx : x ∈ Trace M (L n)) (y : L (n+1)) (hy : y ∈ Trace M (L (n+1))) :
      πM M (entry x y) ∈ f ↔ ZFSet.pair (node M (encode _) x) (node M (encode _) y) ∈ f := by
    rw [entry,π_pair g hx hy]
    rfl
  obtain ⟨y,hy,t⟩ := e n f (sub hf) (by
    intro x hx y hy z hz h1 h2
    have b := same_value (bounded_map.mp h) (node_axis (i := encode _) (x := x) hx)
      ((move x hx y hy).mp h1) ((move x hx z hz).mp h2)
    exact (encode _).injective (π_inj g hy hz b))
  refine ⟨_,node_axis (i := encode _) (x := y) hy,?_⟩
  intro v hv w
  obtain ⟨x,hx,rfl⟩ := lift_axis hv
  exact t x hx ((move _ hx _ hy).mpr w)

theorem catalog_level (n : ℕ) : H n = L (max 2 (n+1)) := by
  have e : max (succ (ℵ₁ : Cardinal.{0})) (succ #(L n)) =
      ℵ_ ((max 2 (n+1) : ℕ) : Ordinal.{0}) := by
    rw [label_card]
    have s : succ (ℵ₁ : Cardinal.{0}) = ℵ_ (2 : Ordinal.{0}) := by
      rw [succ_aleph]
      norm_num
    rw [s,succ_aleph,← Nat.cast_one (R := Ordinal.{0}),← Nat.cast_add]
    have eq : (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) := by simp
    rw [eq]
    exact ((aleph.monotone.comp (Nat.mono_cast (α := Ordinal.{0}))).map_max).symm
  exact congrArg Label e

theorem below_limit {c : Cardinal.{0}} (h : c < κ₀) : ∃ n : ℕ, c ≤ #(L n) := by
  rcases le_total c ℵ₀ with s|s
  · exact ⟨0,s.trans (infiniteL _)⟩
  obtain ⟨o,rfl⟩ := mem_range_aleph_iff.mpr s
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp h)
  exact ⟨n,(label_card _).ge⟩

theorem lower_jump (n : ℕ) : #(L (n+1)) = succ #(L n) := by
  rw [label_card,label_card,succ_aleph,Nat.cast_add,Nat.cast_one]

theorem lower_limit (n : ℕ) : #(L n) < #K := by
  rw [label_card,label_card]
  exact aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)

end
end InvariantsUniversality.FixedMoving.Decoder
