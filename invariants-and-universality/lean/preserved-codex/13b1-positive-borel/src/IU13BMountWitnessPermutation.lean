import IU13BMountWitnessBox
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

theorem perm_code (n s : Nat) :
    Scope.codesIn (fun N _ r => Perm N (r n) (r s)) := by
  apply changeCode (ciAnd (ciMap s n n) (ciAnd (Injective_code n n s)
    (ciBall n (ciBex (n+1) (ciEntry (s+2) 0 1)))))
  intro N U r
  constructor
  · rintro ⟨m,inj,on⟩
    refine ⟨m,?_,?_⟩
    · intro i j hi hj eq
      exact inj i hi j hj _ (m.2 _ hi).1 (m.2 _ hi).2 (eq.symm ▸ (m.2 _ hj).2)
    intro i hi
    obtain ⟨j,jm,edge⟩ := on i hi
    exact ⟨j,jm,map_at m edge⟩
  rintro ⟨m,inj,on⟩
  refine ⟨m,?_,?_⟩
  · intro i hi j hj x _ e g
    exact inj i j hi hj ((map_at m e).trans (map_at m g).symm)
  intro i hi
  obtain ⟨j,jm,eq⟩ := on i hi
  exact ⟨j,jm,eq ▸ (m.2 _ jm).2⟩

def Spell (N : ZFCModel.{0}) (q n L f args σ front : N.obj) :=
  N.Map args n L ∧ Perm N n σ ∧
  (∀ i, N.mem i q → ∀ x, N.mem x L → N.atPair args i x → N.atPair front i x) ∧
  ∀ i, N.mem i n → ∀ j, N.mem j n → ∀ x, N.mem x L →
    N.atPair σ i j → N.atPair args j x → N.atPair f i x

theorem spell_code (q n L f A s a : Nat) : Scope.codesIn (fun N _ r =>
    Spell N (r q) (r n) (r L) (r f) (r A) (r s) (r a)) := by
  exact changeCode (ciAnd (ciMap A n L) (ciAnd (perm_code n s)
    (ciAnd (ciBall q (ciBall (L+1) (ciImp (ciEntry (A+2) 1 0) (ciEntry (a+2) 1 0))))
      (ciBall n (ciBall (n+1) (ciBall (L+2) (ciImp (ciEntry (s+3) 2 1)
        (ciImp (ciEntry (A+3) 1 0) (ciEntry (f+3) 2 0))))))))) (fun _ _ _ => Iff.rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
