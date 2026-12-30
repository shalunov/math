import IU13BMountWitnessPermutation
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

theorem spell_iff (fm : M.Map f M.omega L) (nw : M.mem n M.omega) :
    Spell M q n L f A s A ↔ M.Map A n L ∧ Perm M n s ∧
      ∀ i, M.mem i n → M.app f i = M.app A (M.app s i) := by
  constructor
  · rintro ⟨am,pr,_,ord⟩
    refine ⟨am,pr,?_⟩
    intro j jn
    have pj := pr.1.2 j jn
    have v := am.2 _ pj.1
    exact map_at fm (ord _ jn _ pj.1 _ v.1 pj.2 v.2)
  rintro ⟨am,pr,ord⟩
  refine ⟨am,pr,fun _ _ _ _ h => h,?_⟩
  intro i im j _ x _ ij jx
  have eq := ord _ im
  rw [map_at pr.1 ij,map_at am jx] at eq
  exact eq ▸ (fm.2 _ (M.omega_ord.1 _ nw i im)).2

def Bundle (N : ZFCModel.{0}) (L Sm Ω z o p f : N.obj) :=
  N.Map f Ω L ∧ ∀ i, N.mem i Ω → ∀ x, N.mem x L → N.atPair f i x → ReadValue N L Sm z o p i x

theorem bundle_code (L Sm Ω z o p f : Nat) : Scope.codesIn (fun N _ r =>
    Bundle N (r L) (r Sm) (r Ω) (r z) (r o) (r p) (r f)) :=
  changeCode (ciAnd (ciMap f Ω L) (ciBall Ω (ciBall (L+1) (ciImp (ciEntry (f+2) 1 0)
    (value_code (L+2) (Sm+2) (z+2) (o+2) (p+2) 1 0))))) (fun _ _ _ => Iff.rfl)

theorem bundle_iff : Bundle M L S M.omega M.empty M.one p f ↔ Packs M L S p f := by
  constructor
  · exact fun ⟨m,h⟩ => ⟨m,fun _ iw => h _ iw _ (m.2 _ iw).1 (m.2 _ iw).2⟩
  exact fun ⟨m,h⟩ => ⟨m,fun i iw _ _ ix => map_at m ix ▸ h i iw⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
