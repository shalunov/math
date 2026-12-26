import MBV.BpFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Bip
variable {W : Type u}
open scoped Classical

def withinTwo (G : BooleanSimpleGraph B W) (x y : W) : B :=
  (if x = y then ⊤ else ⊥) ⊔ G.bit x y ⊔ (⨆ z, G.bit x z ⊓ G.bit z y)

def withinThree (G : BooleanSimpleGraph B W) (x y : W) : B :=
  withinTwo G x y ⊔ (⨆ z, ⨆ w, G.bit x z ⊓ G.bit z w ⊓ G.bit w y)

/-- Boolean two-coloring, connectivity by walks of length at most three,
and existence on the context of a pair at distance greater than two. -/
def Test (G : BooleanSimpleGraph B W) (c : B) : Prop :=
  (∃ side : W → B, ∀ x y, c ⊓ G.bit x y ≤
    (side x ⊓ (side y)ᶜ) ⊔ ((side x)ᶜ ⊓ side y)) ∧
  (∀ x y, c ≤ withinThree G x y) ∧
  c ≤ ⨆ x, ⨆ y, (withinTwo G x y)ᶜ

theorem layout_test {X : BooleanSimpleGraph B V} (T : BipLayout X) : Test X ⊤ := by
  refine ⟨⟨fun x => if T.side x then ⊤ else ⊥,?_⟩,?_,?_⟩
  · intro x y
    by_cases h : T.side x = T.side y
    · rw [T.split _ _ h,inf_bot_eq]
      exact bot_le
    cases hx : T.side x <;> cases hy : T.side y <;> simp_all
  · intro x y
    by_cases h : T.side x = T.side y
    · obtain ⟨z,hx,hy⟩ := T.common x y h
      apply le_sup_of_le_left
      apply le_sup_of_le_right
      exact le_iSup_of_le z (by rw [hx,X.symm z y,hy,inf_top_eq])
    obtain ⟨w,hw,_⟩ := T.common y y rfl
    by_cases n : T.side x = T.side w
    swap
    · have same : T.side y = T.side w := by
        cases hx : T.side x <;> cases hy : T.side y <;> cases hz : T.side w <;> simp_all
      have z := (T.split _ _ same).symm.trans hw
      exact le_top.trans (z.ge.trans bot_le)
    obtain ⟨z,hx,hz⟩ := T.common x w n
    apply le_sup_of_le_right
    exact le_iSup_of_le z (le_iSup_of_le w
      (by rw [hx,X.symm z w,hz,X.symm w y,hw,inf_top_eq,inf_top_eq]))
  obtain ⟨x,y,ne,off⟩ := T.far
  apply le_iSup_of_le x
  apply le_iSup_of_le y
  have two : (⨆ z, X.bit x z ⊓ X.bit z y) = ⊥ := by
    apply bot_unique
    apply iSup_le
    intro z
    by_cases h : T.side x = T.side z
    · exact inf_le_left.trans_eq (T.split x z h)
    have same : T.side z = T.side y := by
      cases hx : T.side x <;> cases hy : T.side y <;> cases hz : T.side z <;> simp_all
    exact inf_le_right.trans_eq (T.split z y same)
  rw [withinTwo,ite_eq_right (fun e => ne (congrArg T.side e)),off,two,bot_sup_eq,bot_sup_eq,compl_bot]

local notation "L" => ordLabel ρ.ord

/-- The guest has size ρ, has all degrees below ρ and satisfies the
diameter-three test. There is no constraint on the sizes of the two sides. -/
def Guest (l : Levels ρ) (X : N) (c : B) : Prop :=
  GraphAt L c X ∧ ∃ G : BooleanSimpleGraph B V, Capped l G ∧
    (∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X) ∧ Test G c

theorem Guest.cap {l : Levels ρ} {X : N} {c : B} (h : Guest l X c) : CapName l X c := by
  obtain ⟨a,G,g,e,_⟩ := h
  exact ⟨a,G,g,e⟩

theorem guest_read {l : Levels ρ} {G : BooleanSimpleGraph B V} (cap : Capped l G)
    (test : Nonempty (BipLayout G)) : Guest l (G.readGraph L) ⊤ := by
  obtain ⟨T⟩ := test
  refine ⟨(read_capped cap).1,G,cap,?_,layout_test T⟩
  intro x y
  rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

/-- Host names are arbitrary graphs. Padding with isolates allows smaller
hosts. Embeddings are induced and preserve ambient valencies. -/
def Cover (l : Levels ρ) (J : Type u) (d : B) : Prop :=
  ∃ Y : J → N, (∀ j, GraphAt L d (Y j)) ∧
    ∀ c (X : N), Guest l X c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ E, ValEmbeddingAt L (condition q) X (Y j) E

def number (l : Levels ρ) (d : B) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ Cover l J d}

theorem restrict_guests {l : Levels ρ} {J : Type u} {c : B}
    (cov : NamedValCover l J c) : Cover l J c := by
  obtain ⟨Y,hY,allG⟩ := cov
  exact ⟨Y,fun j => (hY j).1,fun a X h => allG a X h.cap⟩

#print Test
#print Guest
#print Cover
#print axioms layout_test
#print axioms Guest.cap
#print axioms guest_read
#print axioms restrict_guests
end Bip
end MixedBV
end
