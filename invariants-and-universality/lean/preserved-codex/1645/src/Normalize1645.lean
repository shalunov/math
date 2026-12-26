import Sections1645
import TGNames1645

/-! Encode a locally represented section by its first representative
on each Boolean piece. Decoding a moving label uses an ultrafilter
coordinate without assuming it is countably complete. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Set Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

structure Palette (B D X : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) where
  v : Eval B D
  pt : D → Ultra B
  read : ∀ p, v.run {d | (pt d).holds p} = p
  rep : Color κ → D → X
  base : Color κ

namespace Palette
variable (c : Palette B D X κ)

def pick {J : Type u} [Nonempty J] (w : Index B J) (d : D) : J :=
  if h : ∃ i, (c.pt d).holds (w.piece i) then h.choose else Classical.arbitrary J

theorem pick_eq {J : Type u} [Nonempty J] (w : Index B J) (i : J) {d : D}
    (hi : (c.pt d).holds (w.piece i)) : c.pick w d = i := by
  have ht : ∃ i, (c.pt d).holds (w.piece i) := ⟨i,hi⟩
  rw [pick,dite_eq_left ht]
  by_contra ne
  exact (c.pt d).bot ((c.pt d).up (w.apart ne).le_bot ((c.pt d).meet ht.choose_spec hi))

def decode (x : Val B κ) (d : D) : X :=
  let _ : Nonempty (Color κ) := ⟨c.base⟩
  c.rep (c.pick x d) d

theorem decode_at (x : Val B κ) (i : Color κ) : x.piece i ≤ c.v.eqv (c.decode x) (c.rep i) := by
  refine (c.read _).ge.trans (c.v.mono ?_)
  intro d hd
  let _ : Nonempty (Color κ) := ⟨c.base⟩
  exact congrArg (fun j => c.rep j d) (c.pick_eq x i hd)

theorem decode_congr (x y : Val B κ) : x.agree y ≤ c.v.eqv (c.decode x) (c.decode y) :=
  iSup_le fun i => c.v.trans (inf_le_left.trans (c.decode_at x i))
    (c.v.rev (inf_le_right.trans (c.decode_at y i)))

def covered (x : D → X) : Prop := (⊤ : B) ≤ ⨆ i, c.v.eqv x (c.rep i)

theorem hasRep (i : Color κ) : c.covered (c.rep i) := le_iSup_of_le i (c.v.refl _)

theorem hasDecode (x : Val B κ) : c.covered (c.decode x) :=
  x.total.ge.trans (iSup_mono (c.decode_at x))

def first (x : D → X) (i : Color κ) :=
  c.v.eqv x (c.rep i) ⊓ (⨆ j : Iio i, c.v.eqv x (c.rep j.val))ᶜ

theorem total {x : D → X} (h : c.covered x) : (⊤ : B) ≤ ⨆ i, c.first x i := by
  apply h.trans
  refine iSup_le fun i => ?_
  refine wellFounded_lt.induction (C := fun k => c.v.eqv x (c.rep k) ≤ ⨆ j, c.first x j) i ?_
  intro k ih
  let earlier := ⨆ j : Iio k, c.v.eqv x (c.rep j.val)
  have hs : earlier ≤ ⨆ j, c.first x j := iSup_le fun j => ih j.val j.property
  exact (sup_inf_inf_compl (x := c.v.eqv x (c.rep k)) (y := earlier)).ge.trans
    (sup_le (inf_le_right.trans hs) (le_iSup (c.first x) k))

theorem obtain_code (x : D → X) :
    ∃ z : Val B κ, c.covered x → ∀ i, z.piece i ≤ c.first x i := by
  let _ : Nonempty (Color κ) := ⟨c.base⟩
  by_cases h : c.covered x
  · obtain ⟨z,hz⟩ := Index.select _ (c.total h)
    exact ⟨z,fun _ i => (top_inf_eq _).ge.trans (hz i)⟩
  · exact ⟨Test.atom c.base,fun hx => (h hx).elim⟩

def encode (x : D → X) := (c.obtain_code x).choose

theorem encode_at {x : D → X} (hx : c.covered x) (i : Color κ) :
    (c.encode x).piece i ≤ c.first x i := (c.obtain_code x).choose_spec hx i

theorem decoded {x : D → X} (hx : c.covered x) {p : B} :
    p ≤ c.v.eqv (c.decode (c.encode x)) x :=
  le_top.trans ((c.encode x).total.ge.trans (iSup_le fun i =>
    c.v.trans (c.decode_at _ i) (c.v.rev ((c.encode_at hx i).trans inf_le_left))))

theorem noEarlier {x y : D → X} {i j : Color κ} {p : B} (hij : i < j)
    (he : p ≤ c.v.eqv x y) (hi : p ≤ c.first x i) (hj : p ≤ c.first y j) : p ≤ ⊥ := by
  have ht := c.v.trans (c.v.rev he) (hi.trans inf_le_left)
  have hh := ht.trans (le_iSup (fun k : Iio j => c.v.eqv y (c.rep k.val)) ⟨i,hij⟩)
  exact (le_inf hh (hj.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem enc {x y : D → X} (hx : c.covered x) (hy : c.covered y) {p : B}
    (he : p ≤ c.v.eqv x y) : p ≤ (c.encode x).agree (c.encode y) := by
  have split : p = ⨆ i, ⨆ j, (p ⊓ (c.encode x).piece i) ⊓ (c.encode y).piece j := by
    simp only [← inf_iSup_eq, Index.total, inf_top_eq]
  rw [split]
  refine iSup_le fun i => iSup_le fun j => ?_
  let q := (p ⊓ (c.encode x).piece i) ⊓ (c.encode y).piece j
  have he' : q ≤ c.v.eqv x y := inf_le_left.trans (inf_le_left.trans he)
  have hi : q ≤ c.first x i := inf_le_left.trans (inf_le_right.trans (c.encode_at hx i))
  have hj : q ≤ c.first y j := inf_le_right.trans (c.encode_at hy j)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (c.noEarlier lt he' hi hj).trans bot_le
  · exact le_iSup_of_le i (inf_le_inf inf_le_right le_rfl)
  · exact (c.noEarlier gt (c.v.rev he') hj hi).trans bot_le

theorem localTuple [Finite I] (x : I → D → X) (hx : ∀ i, c.covered (x i)) {p b : B}
    (f : ∀ q ≤ p, ∀ i : I → Color κ, (∀ j, q ≤ c.v.eqv (x j) (c.rep (i j))) → q ≤ b) :
    p ≤ b := by
  let _ : Nonempty (Color κ) := ⟨c.base⟩
  refine TG.casesTuple (Equiv.refl (Color κ)) p (fun i => c.encode (x i))
    (fun q h i hi => f q h i fun j => ?_)
  exact (hi j).piece.trans ((c.encode_at (hx j) _).trans inf_le_left)

theorem closure [Finite I] (F : (I → X) → X)
    (hF : ∀ u : I → Color κ, ∃ j, (fun d => F fun i => c.rep (u i) d) = c.rep j)
    {x : I → D → X} (hx : ∀ i, c.covered (x i)) :
    c.covered (fun d => F (fun i => x i d)) := by
  refine c.localTuple x hx fun q _ u hu => ?_
  obtain ⟨j,hj⟩ := hF u
  exact le_iSup_of_le j (by rw [← hj]; exact c.v.cong F hu)

end Palette
end IU1645
end
#print axioms IU1645.Palette.decoded
#print axioms IU1645.Palette.enc
#print axioms IU1645.Palette.closure
