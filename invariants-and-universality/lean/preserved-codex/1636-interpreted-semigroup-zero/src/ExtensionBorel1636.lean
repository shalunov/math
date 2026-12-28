import ExtensionKunen1636

/-! Borel subsets of the internal Cantor square. Membership is tested
against every internal σ-algebra containing the open sets, independently
of the rectangle σ-algebra used to express Kunen. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def SquareOpen {U : Ultra A} (T : Obj U) :=
  ∀ x ∈ reals U, ∀ y ∈ reals U, Edge T x y → ∃ t ∈ naturals U,
    ∀ a ∈ reals U, ∀ b ∈ reals U, matchesTo t x a → matchesTo t y b → Edge T a b

structure OpenSigma {U : Ultra A} (M : Obj U) : Prop where
  subsets : ∀ T ∈ M, Sub T (sq U)
  opens : ∀ T, Sub T (sq U) → SquareOpen T → T ∈ M
  complements : ∀ T ∈ M, HasSet (reals U) M fun x y => ¬ Edge T x y
  unions : ∀ Z : Obj U, (∀ i ∈ naturals U, HasSet (reals U) M (Section Z i)) →
    HasSet (reals U) M fun x y => ∃ i ∈ naturals U, Section Z i x y

def SquareBorel {U : Ultra A} (B : Obj U) := Sub B (sq U) ∧ ∀ M, OpenSigma M → B ∈ M

theorem closed_sections (O i : Obj U) :
    ∃ Z, ∀ j ∈ naturals U, ∀ x ∈ reals U, ∀ y ∈ reals U,
      Section Z j x y ↔ ¬ Edge O (opair i j) (opair x y) := by
  obtain ⟨o,rfl⟩ := onto U O
  obtain ⟨a,rfl⟩ := onto U i
  obtain ⟨Z,_,h⟩ := relation U (naturals U) (sq U)
    (Q := fun j z => ¬ Edge (obj U o) (opair (obj U a) j) z)
    (fun j z => (mem (pair (pair a j) z) o)ᶜ)
    (fun _ => Stable.not (fun _ _ => member (paired (paired reflN inf_le_left) reflN) inf_le_right))
    (fun _ => (stable_edge _ _).not) (fun _ _ => by rw [opair_at,edge_obj,U.neg])
  exact ⟨Z,fun j hj _ hx _ hy => by
    rw [Section,h,and_iff_right hj,sq,pair_iff,and_iff_right (And.intro hx hy)]⟩

theorem open_piece (O i j : Obj U) (ho : IsOpenFamily O)
    (hi : i ∈ naturals U) (hj : j ∈ naturals U) :
    ∃ T, Sub T (sq U) ∧ SquareOpen T ∧ ∀ x ∈ reals U, ∀ y ∈ reals U,
      Edge T x y ↔ Edge O (opair i j) (opair x y) := by
  obtain ⟨o,rfl⟩ := onto U O
  obtain ⟨p,hp⟩ := onto U (opair i j)
  obtain ⟨T,h⟩ := separate U (stable_edge o p) (sq U)
    (Q := fun z => Edge (obj U o) (opair i j) z)
    (fun z => by rw [← hp,edge_obj])
  have r (x) (hx : x ∈ reals U) (y) (hy : y ∈ reals U) :
      Edge T x y ↔ Edge (obj U o) (opair i j) (opair x y) := by
    rw [Edge,h,sq,pair_iff,and_iff_right (And.intro hx hy)]
  refine ⟨T,fun z hz => ((h z).mp hz).1,fun x hx y hy e => ?_,r⟩
  obtain ⟨t,ht,q⟩ := ho i hi j hj x hx y hy ((r _ hx _ hy).mp e)
  exact ⟨t,ht,fun a ha b hb u v => (r _ ha _ hb).mpr (q a ha b hb u v)⟩

theorem borel_of_closed {O B i : Obj U} (ho : IsOpenFamily O) (hi : i ∈ naturals U)
    (hb : Sub B (sq U)) (h : ∀ x ∈ reals U, ∀ y ∈ reals U, Edge B x y ↔
      ∃ j ∈ naturals U, ¬ Edge O (opair i j) (opair x y)) : SquareBorel B := by
  refine ⟨hb,fun M hm => ?_⟩
  obtain ⟨Z,hz⟩ := closed_sections U O i
  have hs (j) (hj : j ∈ naturals U) : HasSet (reals U) M (Section Z j) := by
    obtain ⟨T,s,e,r⟩ := open_piece U O i j ho hi hj
    exact (hm.complements T (hm.opens T s e)).transfer fun x hx y hy =>
      (not_congr (r _ hx _ hy)).trans (hz _ hj _ hx _ hy).symm
  exact ((hm.unions Z hs).transfer (Q := Edge B) fun x hx y hy =>
    (exists_congr fun j => and_congr_right fun hj => hz j hj x hx y hy).trans
      (h x hx y hy).symm).mem hb

theorem borel_decoder (h : FSigmaSquare U) :
    ∃ B : Obj U, BinaryTest B ∧ SquareBorel B := by
  obtain ⟨B,hb⟩ := binary_test U h
  obtain ⟨O,ho,i,hi,e⟩ := hb.2.1
  exact ⟨B,hb,borel_of_closed U ho hi hb.1 e⟩
end IU.Model1636.Extension
