import IU1636NamedInterval
import Normalize1645

/-! The multiplication reduct in the Boolean universe. Like GroupName,
a semigroup has a named subset of the ordinal as carrier. The guest
has a zero, but neither a constant nor zero preservation is required
of the external hosts or their embeddings. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary
abbrev Point (A : Type) [CompleteBooleanAlgebra A] := Val A lam
structure Semi (A : Type) [CompleteBooleanAlgebra A] where
  carrier : Point A → A
  mul : Point A → Point A → Point A

variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {x y z : Point A}
theorem rev (h : p ≤ x.agree y) : p ≤ y.agree x := h.trans_eq (x.agree_symm _)
theorem refl (p : A) (x : Point A) : p ≤ x.agree x := le_top.trans_eq x.agree_self.symm

namespace Semi
variable (G H : Semi A)
def has (p : A) (x : Point A) := p ≤ G.carrier x

structure Laws (p : A) : Prop where
  ext : ∀ q ≤ p, ∀ x y, G.has q x → q ≤ x.agree y → G.has q y
  mul_mem : ∀ q ≤ p, ∀ x y, G.has q x → G.has q y → G.has q (G.mul x y)
  mul_congr : ∀ q ≤ p, ∀ x y z t, G.has q x → G.has q y →
    q ≤ x.agree z → q ≤ y.agree t → q ≤ (G.mul x y).agree (G.mul z t)
  assoc : ∀ q ≤ p, ∀ x y z, G.has q x → G.has q y → G.has q z →
    q ≤ (G.mul (G.mul x y) z).agree (G.mul x (G.mul y z))

structure Embeds (p : A) (f : Point A → Point A) : Prop where
  mem : ∀ q ≤ p, ∀ x, G.has q x → H.has q (f x)
  inj : ∀ q ≤ p, ∀ x y, G.has q x → G.has q y → (q ≤ x.agree y ↔ q ≤ (f x).agree (f y))
  mul : ∀ q ≤ p, ∀ x y, G.has q x → G.has q y →
    q ≤ (f (G.mul x y)).agree (H.mul (f x) (f y))

def eval (o : Point A) (v : ℕ → Point A) : Word → Point A
  | .zero => o
  | .var i => v i
  | .mul u w => G.mul (eval o v u) (eval o v w)

abbrev Theory (A : Type) := Word × Word → A

structure Models (p : A) (E : Theory A) (o : Point A) : Prop extends G.Laws p where
  zero : G.has p o
  left : ∀ q ≤ p, ∀ x, G.has q x → q ≤ (G.mul o x).agree o
  right : ∀ q ≤ p, ∀ x, G.has q x → q ≤ (G.mul x o).agree o
  eqns : ∀ q ≤ p, ∀ w, q ≤ E w → ∀ v, (∀ i, G.has q (v i)) →
    q ≤ (G.eval o v w.1).agree (G.eval o v w.2)

def Counter (E : Theory A) (p : A) : Prop :=
  ∃ (M : Semi A) (o : Point A), M.Models p E o ∧ ∃ a b c, M.has p a ∧ M.has p b ∧ M.has p c ∧
    p ≤ ((M.mul (M.mul a b) c).agree o)ᶜ

def external (E : Theory A) : Problem A where
  Guest := Semi A
  Host := Semi A
  guest p M := ∃ o, M.Models p E o
  host p M := M.Laws p
  fits p M K := ∃ f, M.Embeds K p f

def pad (p : A) (o : Point A) : Semi A where
  carrier x := (p ⊓ G.carrier x) ⊔ (pᶜ ⊓ x.agree o)
  mul x y := Pad.cut p (G.mul x y) o

variable {G H} {o : Point A}
theorem pad_on (h : q ≤ p) : (G.pad p o).has q x ↔ G.has q x := by
  unfold has pad
  simp only
  refine ⟨fun g => ?_,fun g => (le_inf h g).trans le_sup_left⟩
  have t := le_inf h g
  rw [inf_sup_left,← inf_assoc p pᶜ,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq] at t
  exact t.trans (inf_le_right.trans inf_le_right)

theorem pad_off (h : q ≤ pᶜ) : (G.pad p o).has q x ↔ q ≤ x.agree o := by
  refine ⟨fun g => ?_,fun g => (le_inf h g).trans le_sup_right⟩
  have t := le_inf h (show q ≤ p ⊓ G.carrier x ⊔ pᶜ ⊓ x.agree o from g)
  rw [inf_sup_left,← inf_assoc pᶜ p,compl_inf_eq_bot,bot_inf_eq,bot_sup_eq] at t
  exact t.trans (inf_le_right.trans inf_le_right)

theorem pad_laws (h : G.Laws p) (o : Point A) : (G.pad p o).Laws ⊤ := by
  let K := G.pad p o
  have hm (q : A) (hq : q ≤ p) (x y : Point A) :
      q ≤ (K.mul x y).agree (G.mul x y) := hq.trans (Pad.cut_on _ _ _)
  have ho (q : A) (hq : q ≤ pᶜ) (x y : Point A) :
      q ≤ (K.mul x y).agree o := hq.trans (Pad.cut_off _ _ _)
  have on {q : A} {x : Point A} (hx : K.has q x) : G.has (q ⊓ p) x :=
    (pad_on inf_le_right).mp (inf_le_left.trans hx)
  constructor
  · intro q _ x y hx he
    exact Pad.split p ((pad_on inf_le_right).mpr
      (h.ext _ inf_le_right x y (on hx) (inf_le_left.trans he)))
      ((pad_off inf_le_right).mpr (Test.trans (rev (inf_le_left.trans he))
        ((pad_off inf_le_right).mp (inf_le_left.trans hx))))
  · intro q _ x y hx hy
    exact Pad.split p ((pad_on inf_le_right).mpr (h.ext _ inf_le_right _ _
      (h.mul_mem _ inf_le_right x y (on hx) (on hy)) (rev (hm _ inf_le_right x y))))
      ((pad_off inf_le_right).mpr (ho _ inf_le_right x y))
  · intro q _ x y z t hx hy he hf
    exact Pad.split p (Test.trans (hm _ inf_le_right x y)
      (Test.trans (h.mul_congr _ inf_le_right x y z t (on hx) (on hy)
        (inf_le_left.trans he) (inf_le_left.trans hf)) (rev (hm _ inf_le_right z t))))
      (Test.trans (ho _ inf_le_right x y) (rev (ho _ inf_le_right z t)))
  · intro q _ x y z hx hy hz
    have step (x y z t : Point A) (hx : G.has (q ⊓ p) x) (hy : G.has (q ⊓ p) y)
        (e : q ⊓ p ≤ x.agree z) (f : q ⊓ p ≤ y.agree t) :
        q ⊓ p ≤ (G.mul x y).agree (K.mul z t) :=
      Test.trans (h.mul_congr _ inf_le_right _ _ _ _ hx hy e f) (rev (hm _ inf_le_right z t))
    exact Pad.split p (Test.trans (rev (step _ _ _ _ (h.mul_mem _ inf_le_right x y
      (on hx) (on hy)) (on hz) (rev (hm _ inf_le_right x y)) (refl _ _)))
      (Test.trans (h.assoc _ inf_le_right x y z (on hx) (on hy) (on hz))
        (step _ _ _ _ (on hx) (h.mul_mem _ inf_le_right y z (on hy) (on hz))
          (refl _ _) (rev (hm _ inf_le_right y z))))) (Test.trans
      (ho _ inf_le_right (K.mul x y) z) (rev (ho _ inf_le_right x (K.mul y z))))

abbrev Code (A : Type) := (V → A) × (V → V → V → A)
def code (G : Semi A) : Code A :=
  (fun i => G.carrier (TG.point (Equiv.refl V) i),
   fun i j => (G.mul (TG.point (Equiv.refl V) i) (TG.point (Equiv.refl V) j)).piece)

theorem same_code (hg : G.Laws p) (hh : H.Laws ⊤) (hc : (G.pad p o).code = H.code) :
    G.Embeds H p id := by
  let a : V ≃ IU1631.Color lam := Equiv.refl V
  have typed (q : A) (hq : q ≤ p) (x : Point A) (hx : G.has q x) : H.has q x := by
    refine TG.casesName a q x fun r hr i hi => hh.ext r le_top (TG.point a i) x ?_ (rev hi)
    have he : (G.pad p o).carrier (TG.point a i) = H.carrier (TG.point a i) :=
      congrFun (congrArg Prod.fst hc) i
    exact ((pad_on (o := o) (hr.trans hq)).mpr
      (hg.ext r (hr.trans hq) x _ (hr.trans hx) hi)).trans_eq he
  refine ⟨typed,fun _ _ _ _ _ _ => Iff.rfl,?_⟩
  intro q hq x y hx hy
  refine TG.casesName a q x fun r hr i hi => TG.casesName a r y fun u hu j hj => ?_
  have he : (G.pad p o).mul (TG.point a i) (TG.point a j) = H.mul (TG.point a i) (TG.point a j) := by
    have hs := congrFun (congrFun (congrArg Prod.snd hc) i) j
    exact IU1631.agree_eq_top_iff _ _ |>.mp (by
      unfold Index.agree
      change (⨆ k, ((G.pad p o).code.2 i j k) ⊓ (H.code.2 i j k)) = ⊤
      rw [hs]
      exact Index.agree_self _)
  have huq := hu.trans hr
  have hup := huq.trans hq
  have h₁ := hg.mul_congr u hup x y _ _ (huq.trans hx) (huq.trans hy) (hu.trans hi) hj
  have h₂ := hh.mul_congr u le_top x y _ _ (huq.trans (typed _ hq x hx))
    (huq.trans (typed _ hq y hy)) (hu.trans hi) hj
  rw [← he] at h₂
  exact Test.trans h₁ (rev (Test.trans h₂ (hup.trans (Pad.cut_on _ _ _))))

theorem upper (h : IU1635.Hyp lam theta nu) (hs : #A ≤ theta) (E : Theory A) (p : A) :
    (external E).Cover theta.ord p := by
  have hv := (mk_ord_toType lam).le
  have small := IU1635.prod_bound h.big (IU1635.arrow_bound h hv hs)
    (IU1635.arrow_bound h hv (IU1635.arrow_bound h hv (IU1635.arrow_bound h hv hs)))
  let C := {M : Semi A // M.Laws ⊤}
  let f := fun M : C => M.val.code
  let empty : Semi A := ⟨fun _ => ⊥,fun x _ => x⟩
  have ht : empty.Laws ⊤ := by
    exact ⟨fun _ _ _ _ hx _ => hx,fun _ _ _ _ hx _ => hx,
      fun _ _ _ _ _ _ _ _ he _ => he,fun _ _ _ _ _ _ _ _ => refl _ _⟩
  let : Nonempty (Subtype (Set.range f)) := ⟨⟨_,⟨⟨empty,ht⟩,rfl⟩⟩⟩
  obtain ⟨L,hL⟩ := IU1635.list_of_bound ((Cardinal.mk_subtype_le (Set.range f)).trans small)
  choose K hK using fun i => (L i).property
  refine ⟨fun i => (K i).val,fun i => ?_,?_⟩
  · have t := (K i).property
    exact ⟨fun q _ => t.ext q le_top,fun q _ => t.mul_mem q le_top,
      fun q _ => t.mul_congr q le_top,fun q _ => t.assoc q le_top⟩
  · intro q hq _ M hm
    obtain ⟨o,ho⟩ := hm
    let J : C := ⟨M.pad q o,pad_laws ho.toLaws o⟩
    obtain ⟨i,hi⟩ := hL ⟨f J,J,rfl⟩
    exact ⟨q,hq,le_rfl,i,id,same_code (o := o) ho.toLaws (K i).property
      ((hK i).trans (congrArg Subtype.val hi)).symm⟩

end Semi
end IU.Model1636.Hosts
