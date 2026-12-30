import IU13BMountWitnessInterpret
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

def MatchAt (N : ZFCModel.{0}) (φ : Formula) (δ U q key g : N.obj) :=
  ∃ a, N.mem a U ∧ (∀ i x, N.mem i q → N.atPair g i x → N.atPair a i x) ∧ test N φ U δ key a

def Certify (N : ZFCModel.{0}) (φ : Formula) (Ω δ Upper Bank Free Rank Sats z q p : N.obj) :=
  (∀ i, N.mem i Ω → N.atPair Free p i → N.mem i q) ∧
  ∀ β U S K g d m y, N.mem β Upper → N.mem δ β → N.atPair Rank β U → N.atPair Sats β S →
    N.mem K Bank → N.Map g Ω U → d = N.ordered z K → m = N.pair d d → y = N.ordered p m →
    (N.atPair S y g ↔ MatchAt N φ δ U q K g)

theorem table (a₀ : Materials M δ W θ Tower νL Pool Par) (φ : Formula) :
    ∃ R, M.Rel M.omega a₀.rawStock R (Certify M φ M.omega δ (M.succ θ) (M.app W δ)
      a₀.F Tower a₀.sats (M.app a₀.enc M.empty)) := by
  exact M.relate M.omega a₀.rawStock
    (push M.omega (push δ (push (M.succ θ) (push (M.app W δ) (push a₀.F (push Tower
      (push a₀.sats (M.env (M.app a₀.enc M.empty)))))))))
    (fun r => Certify M φ (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 0) (r 1))
    (by
      unfold Certify MatchAt
      sets16410
      apply test_def)

theorem match_iff {φ : Formula} (law : Defines φ) (tr : M.isTrans U)
    (du : M.mem δ U) (ku : M.mem K U) (qw : M.mem q M.omega) (gm : M.Map g M.omega U) :
    MatchAt M φ δ U q K g ↔ PacksFront M U δ K q g query := by
  constructor
  · rintro ⟨a,au,f,h⟩
    exact ⟨a,au,fun _ iq => f _ _ iq (gm.2 _ (M.omega_ord.1 _ qw _ iq)).2,
      (law _ _ _ _ _ tr du ku au).mp h⟩
  rintro ⟨a,au,f,h⟩
  exact ⟨a,au,fun _ _ iq ix => (map_at gm ix) ▸ f _ iq,(law _ _ _ _ _ tr du ku au).mpr h⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
