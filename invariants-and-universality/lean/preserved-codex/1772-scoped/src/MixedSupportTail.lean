import MixedSupportGraph
import MixedContinuum

/-! # Every later tail preserves the isolated head's exact graph number. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport
open Set Order Cardinal EastonGround EastonBV EastonBV.Name SparseSpectrum MixedNames

variable {P U V J : Type u} [Preorder P] [Preorder U]

/-- The roster of all symmetric loopless Boolean edge matrices fits inside
the roster of arbitrary edge matrices, with every graph covering itself. -/
theorem graph_cover_of_card (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (p : P) (hle : #(V × V → PosetRO P) ≤ #J) : BelowBooleanCover L J p := by
  classical
  let G := BooleanSimpleGraph (PosetRO P) V
  let f (g : G) (z : V × V) := g.bit z.1 z.2
  have hf : Function.Injective f := by
    rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ e
    have eab : a = b := funext fun x => funext fun y => congrFun e (x,y)
    subst b
    rfl
  obtain ⟨i⟩ := (Cardinal.le_def G J).1 ((mk_le_of_injective hf).trans hle)
  let A : G := ⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩
  let H := Function.extend i (id : G → G) (fun _ => A)
  refine ⟨H,?_⟩
  intro F q _
  refine ⟨q,le_rfl,i F,_,localNamedEmbedding_check L hL q F _ (Function.Embedding.refl _) ?_⟩
  intro x y
  rw [show H (i F) = F from i.injective.extend_apply ..]
  rfl

theorem Projection.all_cover_iff (π : Projection P U)
    (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hv : #V ≤ c)
    (cap : ∀ X : Type u, #X ≤ c → π.Captures X)
    (hmat : #(V × V → PosetRO U) ≤ c) (p : P) :
    BelowBooleanCover L J p ↔ BelowBooleanCover L J (π.read p) := by
  have hs : #(V × V) ≤ c := by
    rw [mk_prod,lift_id]
    exact (mul_le_mul' hv hv).trans_eq (Cardinal.mul_eq_self hc)
  refine ⟨?_,π.cover_ascent L (cap _ hs) p⟩
  intro h
  rcases le_total c #J with hbig | hsmall
  · exact graph_cover_of_card L hL _ (hmat.trans hbig)
  · exact π.cover_descent L hL (cap _ hs) (cap _ (by
      rw [mk_prod,lift_id,lift_id]
      exact (mul_le_mul' hsmall hs).trans_eq (Cardinal.mul_eq_self hc))) p h

theorem next_cut {κ θ : Cardinal.{u}} (A : GroundScale κ θ)
    (j : Index κ) : ∃ i : Index κ, j < i ∧ Iio i = Iic j := by
  classical
  have hx : ∃ i, j < i := by
    obtain ⟨i,hi⟩ := A.cofinal (A.ν j) (A.below j)
    refine ⟨i,lt_of_not_ge ?_⟩
    intro h
    rcases h.eq_or_lt with rfl | h'
    · exact lt_irrefl _ hi
    · exact hi.not_ge ((lt_succ _).trans ((lt_succ _).trans
        (spacing_all_lt wellFounded_lt A.spacing h'))).le
  let i := wellFounded_lt.min (fun i => j < i) hx
  have hi : j < i := wellFounded_lt.prop_min hx
  refine ⟨i,hi,?_⟩
  ext k
  constructor
  · intro hk
    change k ≤ j
    exact le_of_not_gt fun h => wellFounded_lt.not_lt_min {k | j < k}
      (show k ∈ {k | j < k} from h) (show k < i from hk)
  · intro hk
    exact lt_of_le_of_lt hk hi

variable {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
  (A : GroundScale κ θ) (Q : Index κ → Type u) [∀ i, Preorder (Q i)]
  (D : ∀ i, Q i → Prop)
  (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
  (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i)))
  (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
  (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
  (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
local notation "Pfull" => Full Q

include hκ hdense hclosed hsize gch hcc

/-- The tail beyond any site adds no graph, list or embedding of the
relevant length. Even for longer lists both covering assertions are
true by the head nice-name bound. -/
theorem isolated_head_cover_iff (j : Index κ) (J : Type u) (p : Pfull) :
    BelowBooleanCover (ordLabel (succ (A.ν j)).ord) J p ↔
      BelowBooleanCover (ordLabel (succ (A.ν j)).ord) J (fun k : Iic j => p k) := by
  let := inhabited_blocks A Q hsize
  obtain ⟨i,hji,e⟩ := next_cut A j
  have hτ := (A.regular j).aleph0_le.trans (lt_succ _).le
  have hη := hτ.trans (lt_succ _).le
  have hgap := spacing_all_lt wellFounded_lt A.spacing hji
  let V := (succ (A.ν j)).ord.ToType
  have hv : #V = succ (A.ν j) := mk_ord_toType _
  have hmat : #(V × V → PosetRO (Cut Q (Iic j))) ≤ succ (succ (A.ν j)) := by
    apply nice_count hτ (gch _ hτ) ((A.product_bounds hκ Q hsize gch).2.1 j).le
    · exact DeltaCount.actual_sparse_inclusive_head_cc hκ A Q hsize gch j (hcc j)
    · rw [mk_prod,lift_id,hv,Cardinal.mul_eq_self hτ]
  have cap (X : Type u) (hx : #X ≤ succ (succ (A.ν j))) :
      (restrict Q (Iic j)).Captures X := by
    rw [← e]
    exact freeze hκ A Q D hdense hclosed hsize gch i (hx.trans_lt hgap)
  exact (restrict Q (Iic j)).all_cover_iff _ (ordLabel_inj _) hη
    (hv.trans_le (le_succ _)) cap hmat p

theorem isolated_head_number (j : Index κ) (p : Pfull) :
    namedLocalHostNumber (ordLabel (succ (A.ν j)).ord) p =
      namedLocalHostNumber (ordLabel (succ (A.ν j)).ord) (fun k : Iic j => p k) := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(isolated_head_cover_iff hκ A Q D hdense hclosed hsize gch hcc j J p).mp h⟩
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(isolated_head_cover_iff hκ A Q D hdense hclosed hsize gch hcc j J p).mpr h⟩

end MixedSupport
