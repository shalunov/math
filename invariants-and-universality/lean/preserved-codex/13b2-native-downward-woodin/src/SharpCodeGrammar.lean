import SharpCodeDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Intrinsic tag grammar: each table is functional at each root, and
the active tags at that root equal one of the permitted finite masks.
For the membership language these masks are respectively empty,
equality, membership, predicate, implication and universal. -/
def sharpCodeGrammar (V : ZFCModel.{0}) (Tags Masks e : V.obj) : Prop :=
  (∀ tag i j k, V.mem tag Tags → sharpTagAt V e tag i j →
    sharpTagAt V e tag i k → j = k) ∧
  ∀ i, V.mem i V.omega → ∃ m, V.mem m Masks ∧
    ∀ t, V.mem t Tags → ((∃ j, sharpTagAt V e t i j) ↔ V.mem t m)

/-- The actual grammar-valid subset of the intrinsic code stock,
with its inherited rank. The guard tests a full parser record and hence
does not change when the root is changed. -/
theorem sharp_grammar_codes (V : ZFCModel.{0}) (Tags Child Masks : V.obj) :
    ∃ P Codes Rank,
      V.Product V.omega V.omega P ∧ V.Map Rank Codes V.omega ∧
      (∀ c, V.mem c Codes ↔ ∃ e k i, V.Map e Tags (V.power P) ∧
        V.Map k V.omega V.omega ∧ V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
        sharpParserRanks V Child e k ∧ sharpCodeGrammar V Tags Masks e) ∧
      (∀ e k i, V.Map e Tags (V.power P) → V.Map k V.omega V.omega →
        V.mem i V.omega → sharpParserRanks V Child e k → sharpCodeGrammar V Tags Masks e →
        V.app Rank (V.ordered (V.ordered e k) i) = V.app k i) := by
  obtain ⟨P,C,prior,pdef,mprior,priorCode,read⟩ := sharp_ranked_code_universe V Tags Child
  obtain ⟨Codes,hCodes⟩ := V.cut C (push Tags (push Masks (V.env V.omega)))
    (fun s => ∃ e k i g, g = V.ordered e k ∧ s 0 = V.ordered g i ∧
      (∀ tag j v w, V.mem tag (s 1) → sharpTagAt V e tag j v →
        sharpTagAt V e tag j w → v = w) ∧
      ∀ j, V.mem j (s 3) → ∃ m, V.mem m (s 2) ∧
        ∀ t, V.mem t (s 1) → ((∃ v, sharpTagAt V e t j v) ↔ V.mem t m))
    (by unfold sharpTagAt; int16410)
  change ∀ c, V.mem c Codes ↔ V.mem c C ∧
    (∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ sharpCodeGrammar V Tags Masks e) at hCodes
  have exactC (c : V.obj) : V.mem c Codes ↔ ∃ e k i, V.Map e Tags (V.power P) ∧
      V.Map k V.omega V.omega ∧ V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
      sharpParserRanks V Child e k ∧ sharpCodeGrammar V Tags Masks e := by
    constructor
    · intro hc
      obtain ⟨base,a,b,j,_,rfl,q,h⟩ := (hCodes _).mp hc
      obtain ⟨e,k,i,he,hk,hi,r,d⟩ := (priorCode _).mp base
      obtain ⟨t,_⟩ := ordered_inj (M := V) (q.symm.trans r)
      obtain ⟨ea,_⟩ := ordered_inj (M := V) t
      exact ⟨e,k,i,he,hk,hi,r,d,ea ▸ h⟩
    · rintro ⟨e,k,i,he,hk,hi,rfl,d,h⟩
      exact (hCodes _).mpr ⟨(priorCode _).mpr ⟨e,k,i,he,hk,hi,rfl,d⟩,e,k,i,_,rfl,rfl,h⟩
  obtain ⟨Rank,cut⟩ := V.relate Codes V.omega (V.env prior)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel Codes V.omega Rank (fun c n => V.atPair prior c n) at cut
  have total (c : V.obj) (hc : V.mem c Codes) :
      ∃ n, V.mem n V.omega ∧ V.atPair prior c n ∧
        ∀ m, V.mem m V.omega → V.atPair prior c m → m = n := by
    have old := ((hCodes c).mp hc).1
    exact ⟨_,(mprior.2 c old).1,(mprior.2 c old).2,fun m _ h => (map_at mprior h).symm⟩
  obtain ⟨mrank,agree⟩ := cut.map total
  refine ⟨P,Codes,Rank,pdef,mrank,exactC,?_⟩
  intro e k i he hk hi h g
  have x := (exactC _).mpr ⟨e,k,i,he,hk,hi,rfl,h,g⟩
  exact (map_at mprior (agree _ x)).symm.trans (read e k i he hk hi h)

end IU13B2.Dyadic.InternalTree.Loom
