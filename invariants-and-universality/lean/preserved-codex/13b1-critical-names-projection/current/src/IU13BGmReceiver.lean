import IU13BGmSecond

/-! Complementary games in the same arbitrary model. Determinacy and
the two nonreductions have not been obtained at this step. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {W A P t D' : M.obj}

def complement (M : ZFCModel.{u}) (P A D' : M.obj) :=
  ∀ x, M.mem x D' ↔ M.mem x P ∧ ¬M.mem x A

theorem alternative (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (d : determined M W A) :
    fromSquare M P t A W ∨ toSquare M P t W A := by
  rcases d with ⟨_,h⟩|⟨_,_,_,h⟩
  · exact .inl (from_I z p h)
  · exact .inr (from_II z p h)

theorem two_games (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (c : complement M P A D')
    (d : determined M W A) (d' : determined M W D')
    (l : ¬toSquare M P t W A) (l' : ¬toSquare M P t W D') :
    ∃ f g, outOfSquare M P t f ∧ outOfSquare M P t g ∧
      ∀ a b, real M a → real M b →
        (M.mem (M.app f (M.ordered a b)) W ↔ M.atPair A a b) ∧
        (M.mem (M.app g (M.ordered a b)) W ↔ ¬ M.atPair A a b) := by
  obtain ⟨g,hg,k⟩ := (alternative z p d).resolve_right l
  obtain ⟨f,hf,k'⟩ := (alternative z p d').resolve_right l'
  refine ⟨f,g,hf,hg,?_⟩
  intro a b ha hb
  have j := (z _).mpr ⟨a,b,ha,hb,rfl⟩
  refine ⟨(k' _ _ ha hb).trans ?_,k _ _ ha hb⟩
  constructor
  · exact fun h => Classical.byContradiction fun na => h ((c _).mpr ⟨j,na⟩)
  · exact fun h nd => ((c _).mp nd).2 h

def coded_payoff (M : ZFCModel.{u}) (P W A R : M.obj) :=
  M.Rel P P R (fun j k => ∃ x e u v, j = M.ordered x e ∧ k = M.ordered u v ∧
    M.sub u e ∧ M.sub v e ∧ winII M M.omega W A x e u v)

theorem both_payoffs (z : M.Product (M.power M.omega) (M.power M.omega) P) (W A : M.obj) :
    ∃ D' R R', complement M P A D' ∧ coded_payoff M P W A R ∧ coded_payoff M P W D' R' := by
  obtain ⟨D',c⟩ := M.cut P (M.env A) (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
  obtain ⟨R,r,_⟩ := payoff z W A
  obtain ⟨R',r',_⟩ := payoff z W D'
  exact ⟨D',R,R',c,r,r'⟩

theorem coherent (h : winsI M W A S) (k : winsII M W A H U V) : False := by
  obtain ⟨x,e,u,v,hx,he,hu,hv,r⟩ := full_run M S H U V
  have a : againstII M H U V x e u v := fun _ t => (r _ t).2
  obtain ⟨l,m⟩ := valid_reply k hu hv a
  exact h.2 x e u v hx he hu hv l m (fun _ t => (r _ t).1) (k.2.2.2 _ _ _ _ hx he hu hv a)

end IU13B.ModelBT.Wadge
