import IU4102ActualLimitUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem tripleRankPositive (H : ZF V) {w a z y : V} (hw : omega w)
    (zz : void z) (h : TripleRank w a z y) : ¬ void y := by
  obtain ⟨_,_,f,n,_,_,_,nw,nz,g,ny⟩ := h
  rcases natCases H hw n nw with v|⟨k,kw,sk⟩
  · exact (nz (emptyEq H v zz)).elim
  · obtain ⟨x,kx⟩ := total g.1 kw
    obtain ⟨_,q,_,_,sq⟩ := g.2.2 k n x y sk kx ny
    exact fun hy => hy q ((sq q).mpr (.inr rfl))

theorem tripleTopOmegaSlots (H : ZF V) {w a L z : V} (hw : omega w) (ha : ord a) (la : lim a)
    (lad : ladder w a L) (zz : void z) (triples : ∀ t n y, rel L t n y → TripleRank w a z y) :
    ∀ k, LadderDomain L a k ↔ k ∈ w := by
  obtain ⟨f,af⟩ := total lad.1 (x := a) ⟨.inr rfl,la⟩
  rcases lad.2 a f af with wrong|ok
  · have za := emptyBelow H zz ha la.1
    exact (tripleRankPositive H hw zz (triples a z z ⟨f,af,wrong.2 z za⟩) zz).elim
  · intro k
    constructor
    · rintro ⟨y,g,ag,gy⟩
      exact (typed ok.1 ((unique lad.1 ag af) ▸ gy)).1
    · intro kw
      obtain ⟨y,ky⟩ := total ok.1 kw
      exact ⟨y,f,af,ky⟩

/-- At a genuinely nonzero limit height, construct the two actual spaces
from the printed model hypotheses and give the exact upper injection from
the entire raw quotient to the canonical tower quotient; no spaced layout,
packing schedule, or code-to-quotient map is supplied. -/
theorem actualLimitUpperUniverse (H : ZF V) {w a : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (la : lim a)
    (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P X R Y p,
      ladder w a L ∧ SpacedLadders w a L ∧ tower w a L C E Q ∧ RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ fam R (el a) ∧ graph p (el X) (el Y) ∧
      onto p (el Y) ∧ (∀ z, z ∈ Y ↔ cls (el X) (meet R a) z) ∧ emb (el Y) (row Q a) := by
  obtain ⟨L,l,sp,z,_,zz,tr⟩ := actualSpacedLadders H hw ha cnt
  have dom := tripleTopOmegaSlots H hw ha la l zz tr
  obtain ⟨C,E,Q,tw⟩ := towerExists H hw ha l
  obtain ⟨W,w'⟩ := actualPhysicalWordBank H hw ad ha l sp
  obtain ⟨P,lay,_⟩ := actualLayoutFromSpacedWords H hw ha l sp w'
  obtain ⟨X,_,_,_,_,B,F',R,Y,p,hX,hb,eb,hf,ef,hR,hp,_,ey,_⟩ :=
    actualEvaluatedRawQuotient H hw ha l tw lay
  exact ⟨L,C,E,Q,W,P,X,R,Y,p,l,sp,tw,lay,hX,hR,hp.1,hp.2.1,ey,
    actualLimitQuotientEmbedding H hw ha la l tw dom cnt hb eb hf ef hp⟩

end IU4102.Native
