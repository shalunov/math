import IU13BMountNearTwin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

def RawCut (N : ZFCModel.{0}) (Ω F q B C : N.obj) :=
  N.sub C B ∧ ∀ p, N.mem p B → ∃ c m, p = N.ordered c m ∧
    (N.mem p C ↔ ∀ i, N.mem i Ω → N.atPair F c i → N.mem i q)

theorem rawCut_code (Ω F q B C : Nat) :
    Scope.codesIn (fun N _ r => RawCut N (r Ω) (r F) (r q) (r B) (r C)) := by
  refine Scope.ciChange (Scope.ciAnd (Scope.ciSub C B)
    (Scope.ciBall B (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 2 1 0)
      (Scope.ciIff (Scope.ciMem 2 (C+3)) (Scope.ciBall (Ω+3)
        (Scope.ciImp (Scope.ciEntry (F+4) 2 0) (Scope.ciMem 0 (q+4)))))))))) ?_
  intro N U tr r m
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h p pb
    obtain ⟨c,_,m,_,rest⟩ := h _ pb
    exact ⟨c,m,rest⟩
  intro h p pb
  obtain ⟨c,a,rfl,rest⟩ := h _ pb
  obtain ⟨cu,au⟩ := ordered_parts tr (tr _ (m B) _ pb)
  exact ⟨c,cu,a,au,rfl,rest⟩

theorem rawCut_iff (a₀ : Materials M δ W θ Tower νL Pool Par) (sub : M.sub B a₀.codes) :
    RawCut M M.omega a₀.F q B C ↔
    ∀ p, M.mem p C ↔ M.mem p B ∧ Rule5FreeInPrefix M a₀.free p q := by
  have read (p c m) (pb : M.mem p B) (eq : p = M.ordered c m) :
      (∀ i, M.mem i M.omega → M.atPair a₀.F c i → M.mem i q) ↔
      Rule5FreeInPrefix M a₀.free p q := by
    obtain ⟨r,v,rc,vn,equal⟩ := (a₀.prod _).mp (sub _ pb)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (equal.symm.trans eq)
    subst p
    exact ⟨fun h i a => let b := (a₀.lift _ _ rc vn i).mp a; h i b.1 b.2,
      fun h i iw f => h i ((a₀.lift _ _ rc vn i).mpr ⟨iw,f⟩)⟩
  constructor
  · rintro ⟨s,t⟩ p
    have step (pb : M.mem p B) : M.mem p C ↔ Rule5FreeInPrefix M a₀.free p q := by
      obtain ⟨c,m,eq,h⟩ := t _ pb
      exact h.trans (read p c m pb eq)
    exact ⟨fun pc => ⟨s _ pc,(step (s _ pc)).mp pc⟩,fun h => (step h.1).mpr h.2⟩
  intro h
  refine ⟨fun p pc => ((h _).mp pc).1,?_⟩
  intro p pb
  obtain ⟨c,m,_,_,eq⟩ := (a₀.prod _).mp (sub _ pb)
  exact ⟨c,m,eq,(h _).trans ((and_iff_right pb).trans (read p c m pb eq).symm)⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
