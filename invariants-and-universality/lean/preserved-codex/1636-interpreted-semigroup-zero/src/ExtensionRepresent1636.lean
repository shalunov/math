import ExtensionBinary1636

/-! The same bit of the same square works at all smaller sizes.
Universality is over the internal power set, with no regularity condition
on the tables or on their labels. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def Represents {U : Ultra A} (B K : Obj U) :=
  ∀ T, Sub T (product K K) →
    ∃ F G, Arr F K (reals U) ∧ Arr G K (reals U) ∧
      ∀ x y a b, Edge F x a → Edge G y b → (Edge T x y ↔ Edge B a b)

def BinaryTest {U : Ultra A} (B : Obj U) :=
  Sub B (sq U) ∧ (∃ O, IsOpenFamily O ∧ ∃ i ∈ naturals U,
    ∀ x ∈ reals U, ∀ y ∈ reals U, Edge B x y ↔
      ∃ j ∈ naturals U, ¬ Edge O (opair i j) (opair x y)) ∧
    ∀ K J, Inj J K (reals U) → Represents B K

theorem represents_all {D B i : Obj U} (h : UniversalSquare U D)
    (hi : i ∈ naturals U) (hb : ∀ z ∈ sq U, z ∈ B ↔ ∃ t, Edge D z t ∧ i ∈ t)
    (K J : Obj U) (hj : Inj J K (reals U)) : Represents B K := by
  intro T _
  obtain ⟨P,_,hp⟩ := push_table U hj T
  obtain ⟨C,hc,he⟩ := characteristic U P i hi
  obtain ⟨F,G,hf,hg,r⟩ := h.2 C hc
  obtain ⟨H,hH,hx⟩ := compose U hj.1 hf
  obtain ⟨L,hL,hy⟩ := compose U hj.1 hg
  refine ⟨H,L,hH,hL,fun x y a b hxa hyb => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hj.1.value (hH.bounds hxa).1
  obtain ⟨v,hv,hv'⟩ := hj.1.value (hL.bounds hyb).1
  obtain ⟨z,_,hz⟩ := hc.value ((pair_iff U ..).mpr ⟨hw,hv⟩)
  obtain ⟨c,d,fc,gd,hd⟩ := r w hw v hv z hz
  rw [hH.unique hxa (hx _ _ _ hw' fc),hL.unique hyb (hy _ _ _ hv' gd)]
  refine (hp _ _ _ _ hw' hv').trans ((he _ _ hz).trans ?_)
  exact ((show i ∈ z ↔ ∃ t, Edge D (opair c d) t ∧ i ∈ t from
    ⟨fun h => ⟨z,hd,h⟩,fun ⟨t,ht,hi'⟩ => (h.1.unique ht hd) ▸ hi'⟩).trans
      (hb _ (h.1.bounds hd).1).symm)

theorem binary_test (h : FSigmaSquare U) : ∃ B : Obj U, BinaryTest B := by
  obtain ⟨D,O,hD,hO,ho⟩ := h
  let i := obj U (num 0)
  have hi : i ∈ naturals U := U.up (num_mem 0) U.top
  obtain ⟨B,hB,hb⟩ := projection_rel U D i
  refine ⟨B,hB,⟨O,hO,i,hi,fun x hx y hy => ?_⟩,represents_all U hD hi hb⟩
  have hp : opair x y ∈ sq U := (pair_iff U ..).mpr ⟨hx,hy⟩
  obtain ⟨z,_,hz⟩ := hD.1.value hp
  refine (hb _ hp).trans (Iff.trans ?_ (ho x hx y hy z hz i hi))
  exact ⟨fun ⟨t,ht,h'⟩ => (hD.1.unique ht hz) ▸ h',fun h' => ⟨z,hz,h'⟩⟩
end IU.Model1636.Extension
