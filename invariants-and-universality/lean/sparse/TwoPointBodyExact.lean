module
public import MarkedBodyCodeExact
public import DefaultBridgeBankExact
public import ForestMenuCoverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTheorem
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}}

structure TwoPoint (A : Packet P κ m b) : Prop where
  two : Cardinal.mk A.points = 2
  one : ∀ t, t = A.first
  closed : ∀ x, A.exit x = none

variable {A : Packet P κ m b} (h : TwoPoint A)

def canonicalPoint (x : A.points) : ULift.{u} Bool := if x = A.parent then ⟨false⟩ else ⟨true⟩

include h in
theorem canonicalPoint_inj : Function.Injective (canonicalPoint (A:=A)) := by
  intro x y he
  obtain ⟨z,hz,hRest⟩ := (Cardinal.mk_eq_two_iff' A.parent).mp h.two
  by_cases hx : x = A.parent <;> by_cases hy : y = A.parent
  · exact hx.trans hy.symm
  · simp [canonicalPoint,hx,hy] at he
  · simp [canonicalPoint,hx,hy] at he
  · exact (hRest x hx).trans (hRest y hy).symm

include h in
theorem canonicalPoint_surj : Function.Surjective (canonicalPoint (A:=A)) := by
  obtain ⟨z,hz,_⟩ := (Cardinal.mk_eq_two_iff' A.parent).mp h.two
  rintro ⟨p⟩
  cases p
  · exact ⟨A.parent,by simp [canonicalPoint]⟩
  · exact ⟨z,by simp [canonicalPoint,hz]⟩

def twoNaming : Naming A (ULift.{u} Bool) where
  point := ⟨canonicalPoint,canonicalPoint_inj h⟩
  tag := ⟨fun _ => ⟨false⟩,fun t s _ => (h.one t).trans (h.one s).symm⟩

include h in
theorem pair_piece_adj {t : A.tags} {x y : A.points} :
    (A.sys.piece t).Adj x y ↔ x ≠ y := by
  refine ⟨Adj.ne,?_⟩
  obtain ⟨a,b,hab⟩ := (A.whole t).hasEdge
  obtain ⟨c,_,hR⟩ := (Cardinal.mk_eq_two_iff' a).mp h.two
  have hb : b = c := hR b hab.ne.symm
  intro hxy
  by_cases hx : x = a
  · have hy : y ≠ a := fun he => hxy (hx.trans he.symm)
    exact hx.symm ▸ ((hR y hy).trans hb.symm).symm ▸ hab
  · have hy : y = a := by
      by_contra hn
      exact hxy ((hR x hx).trans (hR y hn).symm)
    exact ((hR x hx).trans hb.symm).symm ▸ hy.symm ▸ hab.symm

def unitDiagram (κ : Cardinal.{u}) : Diagram (ULift.{u} Bool) (InfLevel κ) where
  points := Set.univ
  tags := {⟨false⟩}
  edge := {z | z.1 = ⟨false⟩ ∧ z.2.1 ≠ z.2.2}
  mark := ∅
  center := ⟨false⟩

theorem diagram_ext {D L : Type u} {x y : Diagram D L} (hP : x.points = y.points)
    (hT : x.tags = y.tags) (hE : x.edge = y.edge) (hX : x.mark = y.mark)
    (hR : x.center = y.center) : x = y := by
  cases x
  cases y
  congr

theorem two_diagram : diagram (twoNaming h) = unitDiagram κ := by
  have hP : (diagram (twoNaming h)).points = (unitDiagram κ).points :=
    Set.range_eq_univ.mpr (canonicalPoint_surj h)
  have hT : (diagram (twoNaming h)).tags = (unitDiagram κ).tags := by
    ext t
    exact ⟨fun ⟨_,he⟩ => he.symm,fun he => ⟨A.first,he.symm⟩⟩
  have hE : (diagram (twoNaming h)).edge = (unitDiagram κ).edge := by
    ext z
    rcases z with ⟨q,x,y⟩
    constructor
    · rintro ⟨t,v,w,hvw,he⟩
      have hj := congrArg Prod.fst he
      have hx := congrArg (fun p => p.2.1) he
      have hy := congrArg (fun p => p.2.2) he
      have hn : canonicalPoint v ≠ canonicalPoint w := fun h' => hvw.ne (canonicalPoint_inj h h')
      exact ⟨hj.symm,fun h' => hn (hx.trans (h'.trans hy.symm))⟩
    · rintro ⟨rfl,hxy⟩
      obtain ⟨v,rfl⟩ := canonicalPoint_surj h x
      obtain ⟨w,rfl⟩ := canonicalPoint_surj h y
      exact ⟨A.first,v,w,pair_piece_adj h |>.mpr (fun h => hxy (congrArg canonicalPoint h)),rfl⟩
  have hX : (diagram (twoNaming h)).mark = (unitDiagram κ).mark := by
    ext z
    refine ⟨fun ⟨x,hx,_⟩ => ?_,fun h => h.elim⟩
    rw [h.closed] at hx
    cases hx
  have hR : (diagram (twoNaming h)).center = (unitDiagram κ).center := by
    change canonicalPoint A.parent = ⟨false⟩
    simp [canonicalPoint]
  exact diagram_ext hP hT hE hX hR

theorem two_point_dominate {A B : Packet P κ m b} (hA : TwoPoint A) (hB : TwoPoint B) (hb : ℵ₀ ≤ b) :
    A ≤ B :=
  ⟨equal_diagram_emb (twoNaming hA) (twoNaming hB)
    ((two_diagram hA).trans (two_diagram hB).symm) hb⟩

theorem default_two (h₂ : 2 ≤ m) (hb : ℵ₀ ≤ b) :
    TwoPoint (BridgePacket.defaultPacket P κ m b h₂ hb) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · let E := Relabel.asSmall ((BridgePacket.base_size : Cardinal.mk (BridgePacket.V.{u}) = 2).trans_le
      ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hb))
    exact (Cardinal.mk_congr E.symm).trans BridgePacket.base_size
  · let E := Relabel.asSmall ((BridgePacket.tag_size : Cardinal.mk (BridgePacket.B.{u}) = 1).trans_le
      ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hb))
    intro t
    exact E.symm.injective (Subsingleton.elim _ _)

#print axioms default_two
#print axioms two_point_dominate
end
end IU.Root.BlockIncidence.WholeStar.Body
