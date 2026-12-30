import IU13BNativeRule5TypedPhase
import IU13BNativeRule5SignedTables

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Restrict the given hierarchy to δ itself before forming its
ordinary languages. This construction is independent of all plays. -/
theorem original_rank_languages {δ W : V.obj} (lev : levels V δ W) (Codes : V.obj) :
    ∃ Languages, V.Map Languages δ (V.power Codes) ∧
      ∀ i, V.mem i δ → ∀ p, V.mem p (V.app Languages i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p := by
  obtain ⟨T,wm⟩ := lev.1
  obtain ⟨Reg,r⟩ := V.relate δ T (V.env W) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel δ T Reg (V.atPair W) at r
  obtain ⟨rm,reg⟩ := r.map (by
    intro i id
    have a := wm.2 i (below_top id)
    exact ⟨_,a.1,a.2,fun _ _ e => (map_at wm e).symm⟩)
  obtain ⟨Languages,lm,lang⟩ := native_ordinary_rank_languages (Pack := Codes) rm
  refine ⟨Languages,lm,?_⟩
  intro i id p
  rw [map_at wm (reg i id)]
  exact lang i id p

/-- The two Rule 5 branches use the very same token stock, languages,
dcp tests, root predicate and realization relation. The subtype,
high and cap fields are supplied by the other rules of the game.
The realization and root predicates read exactly the supplied ranked
satisfaction graph. -/
theorem original_gstar_registry {δ W : V.obj} (lev : levels V δ W)
    (Rank Sats Tree νL Ranks Top Codes Free Largest Inside Inacc Stretch Marks
      Subtype High Cap : V.obj) :
    ∃ Atoms : GStarAtoms V, ∃ Payload Lang Cells Pairs Real,
      Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free
        Largest Inside Inacc Stretch Atoms.elastic ∧
      V.Product V.omega Top Cells ∧ V.Product Ranks (V.power Cells) Pairs ∧
      V.Rel Atoms.types Pairs Real
        (NativeRule6RankRealized V V.omega Rank Atoms.arity Lang Payload Sats) ∧
      V.Rel Atoms.types Atoms.types Atoms.exceeds
        (NativeActualRankExceeds V Atoms.arity Atoms.domain Rank Real) ∧
      (∀ u, V.mem u Atoms.root ↔ V.mem u Atoms.types ∧
        RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Atoms.arity Payload u) ∧
      V.Map Atoms.arity Atoms.types V.omega ∧ V.Map Payload Atoms.types (V.power Codes) ∧
      (∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b) ∧
      (∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes →
        V.mem (token V d a b) (V.app W δ) →
          V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
          V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b) ∧
      V.Map Lang Atoms.types (V.power Codes) ∧
      (∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
        ∀ p, V.mem p (V.app Lang u) ↔
          (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a) ∧
      V.Map Atoms.domain Atoms.types δ ∧ Atoms.X = V.two ∧
      Atoms.subtype = Subtype ∧ Atoms.high = High ∧ Atoms.cap = Cap ∧
      V.sub Atoms.types (V.app W δ) ∧
      (∀ u, V.mem u Atoms.types → ∃ q, V.mem q V.omega ∧ V.atPair Atoms.arity u (V.succ q)) := by
  obtain ⟨Tokens,Dom,Arity,Payload,sub,dm,am,pm,succ,stock⟩ :=
    original_token_stock V (V.app W δ) δ Codes
  obtain ⟨Languages,lm,language⟩ := original_rank_languages lev Codes
  obtain ⟨Lang,lmLang,langs⟩ := original_token_language (F := Free) dm am lm
  obtain ⟨Elastic,tables⟩ := rule5_dcp_tables (Free := Free) (Largest := Largest)
    (Inside := Inside) (Inacc := Inacc) (Stretch := Stretch) dm am pm succ
  obtain ⟨Roots,roots⟩ := root_registry V Tokens Tree νL Rank Sats Lang Arity Payload
  obtain ⟨Cells,Pairs,Real,Exceeds,cells,pairs,real,ext⟩ :=
    native_rule6_rank_tables V Tokens Ranks Top Rank Arity Dom Lang Payload Sats
  let Atoms : GStarAtoms V :=
    ⟨V.two,Tokens,Arity,Dom,Elastic,Roots,Exceeds,Subtype,High,Cap,
      ActualPayloadNode V Payload Marks⟩
  refine ⟨Atoms,Payload,Lang,Cells,Pairs,Real,tables,cells,pairs,real,ext,roots,am,pm,
    fun _ _ _ => Iff.rfl,stock,lmLang,?_,dm,rfl,rfl,rfl,rfl,sub,succ⟩
  intro u d a uu ud ua p
  exact (langs _ _ _ uu ud ua p).trans
    (and_congr (language _ (pair_domain dm ud).2 p) Iff.rfl)

end IU13B1.RankClock.Rule5
