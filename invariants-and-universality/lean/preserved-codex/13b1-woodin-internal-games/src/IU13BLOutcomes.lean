import IU13BLLosing

/-! On every quadruple of tapes in M, including illegal replies,
both signs of the actual set of winning transcripts have explicit
existential-universal tests. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {F d P W I A D R S x y a b e u v i j Q H f z k T C : M.obj}

def Outcomes (M : ZFCModel.{u}) (F d k R S Q : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ Play M F d k R S x e u v) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ Play M F d k S R x e u v)

theorem outcomes (w : words M F) (m : M.Map d F M.omega) (s : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (r : Defines M A (Hit M M.omega k R)) (t : Defines M D (Hit M M.omega k S))
    (q : coded_payoff M P I A Q) : Outcomes M F d k R S Q := by
  intro x e u v hx he hu hv
  have win := win_iff w m s c p cd r t hx he hu hv
  have loss := win_iff w m s c p (reverse_complement a cd) t r hx he hu hv
  rw [payoff_value p q hx he hu hv]
  constructor
  · rw [win]
  · rw [←loss,←lose_iff p cd he]
    constructor
    · intro h
      by_cases a : M.sub u e
      · by_cases b : M.sub v e
        · exact .inr (.inr (fun k => h ⟨a,b,k⟩))
        exact .inr (.inl b)
      exact .inl a
    · exact fun h k => h.elim (fun n => n k.1)
        fun g => g.elim (fun n => n k.2.1) fun n => n k.2.2

def SigmaTwo (M : ZFCModel.{u}) (A : M.obj) :=
  ∃ R, OpenMatrix M R ∧ Defines M A (matrix M R)

theorem two_outcomes (w : words M F) (m : M.Map d F M.omega) (s : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D) (q : coded_payoff M P I A Q)
    (h : coded_payoff M P I D H)
    (n : Numbering M k) (l : SigmaTwo M A) (g : SigmaTwo M D) :
    ∃ R S, real M R ∧ real M S ∧ Outcomes M F d k R S Q ∧ Outcomes M F d k S R H := by
  obtain ⟨_,u,j⟩ := l
  obtain ⟨_,v,i⟩ := g
  obtain ⟨R,hr,r⟩ := defines_code n u j
  obtain ⟨S,hs,t⟩ := defines_code n v i
  exact ⟨R,S,hr,hs,outcomes w m s c p a cd r t q,outcomes w m s c p
    (fun _ h => ((cd _).mp h).1) (reverse_complement a cd) t r h⟩

end IU13B.ModelBT.Wadge.Projective
