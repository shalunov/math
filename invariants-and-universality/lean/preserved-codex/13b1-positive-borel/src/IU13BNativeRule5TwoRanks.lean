import IU13BNativeRule5CofinalMove
import IU13BNativeRule5LowerBank
import IU13BNativeRule5Minus
import IU13BNativeRule5Frame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Code membership and interpretation only. The semantics of the
three frame tests is then proved from the moving ranks. -/
def RegisteredRead (V : ZFCModel.{0}) (F q C S h R : V.obj) (meaning : Prop) : Prop :=
  ∃ p, V.atPair R q p ∧ V.mem p C ∧ Rule5FreeInPrefix V F p q ∧
    (V.atPair S p h ↔ meaning)

def FrameReads (V : ZFCModel.{0})
    (F q C S h Largest Inside Inacc U Low δ τ : V.obj) : Prop :=
  RegisteredRead V F q C S h Largest
    (∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula) ∧
  RegisteredRead V F q C S h Inside
    (V.mem δ Low ∧ V.mem τ Low ∧ ∀ i, V.mem i q → V.mem (V.app h i) Low) ∧
  RegisteredRead V F q C S h Inacc (RankInaccessibleAt V U δ)

theorem frame_tests {F q C S h Largest Inside Inacc Stretch U Low δ τ : V.obj}
    (read : FrameReads V F q C S h Largest Inside Inacc U Low δ τ)
    (largest : ∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula)
    (dl : V.mem δ Low) (tl : V.mem τ Low)
    (kept : ∀ i, V.mem i q → V.mem (V.app h i) Low)
    (inacc : RankInaccessibleAt V U δ)
    (stretch : Rule5RegisteredTest V F q C S h Stretch) :
    Rule5Tests V F q C S h Largest Inside Inacc Stretch := by
  obtain ⟨⟨p,pr,pc,pf,ps⟩,⟨b,br,bc,bf,bs⟩,⟨i,ir,ic,fi,ih⟩⟩ := read
  exact ⟨⟨p,pr,pc,pf,ps.mpr largest⟩,⟨b,br,bc,bf,bs.mpr ⟨dl,tl,kept⟩⟩,
    ⟨i,ir,ic,fi,ih.mpr inacc⟩,stretch⟩

/-- Choose the critical point with the signed lower type bank.
The full token and its free-slot restriction still use the upper
assignment. The exact code-level relativization is an explicit
conditional read. The final implication records the remaining tests. -/
theorem lower_cofinal_nonroot_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Moves Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Ranks Top Rank Lang Sats Cells Pairs Real
      W Raw Names Pool F θ Tower SLow hist n l k t s prev lens words subtypes xs i branch WordStock
      β Low High C₀ T₀ S₀ S₁ g h Tree f Γ v mark : V.obj}
    (tables : Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free Largest Inside Inacc Stretch Atoms.elastic)
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Atoms.types Pairs Real (NativeRule6RankRealized V V.omega Rank Atoms.arity Lang Payload Sats))
    (ext : V.Rel Atoms.types Atoms.types Atoms.exceeds (NativeActualRankExceeds V Atoms.arity Atoms.domain Rank Real))
    (am : V.Map Atoms.arity Atoms.types V.omega) (pm : V.Map Payload Atoms.types (V.power Codes))
    (auth : ∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b)
    (lengthMap : V.Map Length H V.omega) (prevMap : V.Map Prev H PrevT)
    (lensMap : V.Map Lens H LensT) (wordMap : V.Map Words H WordsT)
    (subtypeMap : V.Map Subtypes H SubtypesT) (inputMap : V.Map Inputs H InputsT)
    (hh : V.mem hist H)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (lm : V.Map lens n V.omega)
    (wm : V.Map words n WordStock) (sm : V.Map subtypes n Atoms.types)
    (len : V.atPair lens l i) (step : k = V.succ i)
    (om : V.Map (V.app words l) i V.omega) (tm : V.Map t k V.omega)
    (bm : V.Map branch V.omega V.omega)
    (oldRead : V.sub (V.app words l) branch) (newRead : V.sub t branch)
    (xm : V.Map xs n Atoms.X) (ss : V.Map s k Atoms.X) (sread : V.sub s xs)
    (wA : V.atPair Atoms.arity (V.app subtypes l) (V.succ (V.succ i)))
    (prevOK : V.mem prev Atoms.types)
    (oβ : V.Ordinal β) (νr : V.mem (V.succ β) Ranks)
    (ηr : V.mem (V.succ (V.succ (V.succ β))) Ranks)
    (low : V.sub Low Top) (high : V.sub High Top)
    (newRank : V.atPair Rank (V.succ β) Low)
    (oldRank : V.atPair Rank (V.succ (V.succ (V.succ β))) High)
    (wC : V.atPair Lang (V.app subtypes l) C₀) (wT : V.atPair Payload (V.app subtypes l) T₀)
    (oldSat : V.atPair Sats (V.succ (V.succ (V.succ β))) S₀)
    (newSat : V.atPair Sats (V.succ β) S₁)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (oldTruth : ∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.atPair S₀ c g)
    (fm : V.Map f k Γ) (old : NativeRule6Tuple V Tree f i β g)
    (new : NativeRule6Tuple V Tree f k β h)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) (V.app W δ) →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a)
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (scope : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (upper : Low = V.app Tower (V.succ β))
    (rankRead : V.atPair Rank β (V.app Tower β)) (lowSat : V.atPair Sats β SLow)
    (treeLower : V.mem Tree (V.app Tower β))
    (pairsLower : ∀ j, V.mem j k → V.mem (V.ordered j (V.app f j)) (V.app Tower β))
    (rawδ : V.mem Raw (V.app W δ)) (prod : V.Product Raw Names Codes)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (dm : V.Map Atoms.domain Atoms.types δ) (xd : V.mem rankX δ)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (marked : V.atPair Marks (V.ordered s t) mark)
    (markFree : Rule5FreeInPrefix V Free mark (V.succ (V.succ k)))
    (nodeRead : V.atPair S₁ mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree)
    (node : V.mem (V.ordered v (V.ordered k t)) Tree) :
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V Low δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y Low) r nativeLargestFormula) ∧
    (∀ i, V.mem i (V.succ k) → ∃ y, V.mem y Low ∧ V.mem (V.app h i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank β (V.app Tower β) ∧ V.atPair Sats β SLow ∧
      NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty (V.succ k) h a ∧
      (∀ i, V.mem i (V.succ k) → V.app a i = V.app h i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S₁ h (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p (V.succ k))) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S₁ h (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app W δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ StrongBelow V δ Signed τ ∧
          (∀ j, V.mem j δ → ∃ α, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (V.succ (V.succ (V.succ α))) δ ∧ Strength V δ Signed τ (V.succ (V.succ (V.succ α)))) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          (∀ Relativize, V.Map Relativize (V.app Lq τ) (V.app Lq τ) →
            (∀ p, V.mem p (V.app Lq τ) → ∃ r, V.mem r (V.app Lq τ) ∧ V.atPair Relativize p r ∧
              (V.atPair S₁ r h ↔ V.atPair SLow p a)) →
            ∃ M, MinusCut V (V.app Lq τ) Relativize (V.app Bq τ) M ∧ M = V.app Lower τ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u (V.succ (V.succ k)) ∧
          u = token V τ (V.succ k) (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p (V.succ (V.succ k))) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
          V.atPair Atoms.exceeds u (V.app subtypes l) ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Stretch) ∧
          (V.mem (IITriple V l t u) Moves →
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s) →
            V.mem mark (V.app L τ) →
            FrameReads V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Low (V.app Tower β) δ τ →
            Rule5RegisteredTest V Free (V.succ k) (V.app Lq τ) S₁ h Stretch →
            V.atPair A hist (IITriple V l t u)) := by
  obtain ⟨lnn,iw⟩ := pair_domain lm len
  have kw : V.mem k V.omega := step.symm ▸ V.laws.infinity.1.2 _ iw
  have qw := V.laws.infinity.1.2 _ kw
  have ne : n ≠ V.empty := nonempty_set lnn
  have sm' : V.Map (V.app Subtypes hist) (V.app Length hist) Atoms.types := by
    rw [map_at subtypeMap sr,map_at lengthMap ln]
    exact sm
  have prev' : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Atoms.types := by
    rw [map_at lengthMap ln,map_at prevMap pv]
    exact fun _ => prevOK
  have bθ := below_le oθ scope (at_top _ _)
  have wb := (ord_mem oθ bθ).1 _ db _ wood.1.2.1
  obtain ⟨_,incl,_,nat⟩ := native_moving_scope_bounds oθ tower scope wb
  have zl := nat _ V.laws.infinity.1.1
  have zu : V.mem V.empty Low := upper.symm ▸ incl _ zl
  have kept : ∀ i, V.mem i (V.succ k) → V.mem (V.app h i) (V.app Tower β) := by
    exact native_rule6_kept_values kw fm hm new treeLower pairsLower
  obtain ⟨a,cutA,priorA,_⟩ := native_moving_dcp_assignment (V.omega_ord.1 _ qw)
    hm zl zu kept
  have incδ : V.sub (V.app W δ) Low := by
    rw [upper,← tower.agree lev oθ (below_top (oθ.1 _ bθ _ db)) (at_top _ _)]
    exact tower.mono oθ scope (below_top db)
  have inacc := native_rank_inaccessible_true wood.1 lev incδ
  have largest : ∀ r, sharpClassSat V.mem (fun y => V.mem y Low) r nativeLargestFormula := by
    rw [upper]
    exact native_largest_formula_realized oθ tower scope
  have inside : ∀ i, V.mem i (V.succ k) → ∃ y, V.mem y Low ∧ V.mem (V.app h i) y := by
    rw [upper]
    exact (native_inside_prefix_iff (q := (V.succ k)) (h := h) oθ tower scope).mpr kept
  obtain ⟨L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,ll,bb,full,truth,sub,pr,pc,ls,bs,agree,
    small,lowMap,lowTruth,rows,oldcut,tags,bank,select⟩ :=
    cofinal_lower_history S₁ h SLow a wood lev rawδ prod names lengthMap hh dm sm' prev' xd freeLift qw
  have language : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d →
      V.atPair Atoms.arity u a → ∀ p, V.mem p (V.app Lang u) ↔
      V.mem p (V.app L d) ∧ Rule5FreeInPrefix V Free p a := by
    intro u d a ut ud ua p
    rw [full _ (pair_domain dm ud).2]
    exact langs _ _ _ ut ud ua p
  obtain ⟨A,phase,row⟩ := actual_original_phase_A Atoms (Moves := Moves)
    (Ranked := Ranked) (rankX := rankX) pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
  refine ⟨A,phase,row _ hh,inacc,largest,inside,a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,rankRead,lowSat,cutA,priorA,ll,bb,full,truth,sub,pr,pc,ls,bs,
    agree,small,lowMap,lowTruth,rows,oldcut,tags,bank,?_⟩
  intro ζ zd
  obtain ⟨τ,_,zt,td,ht,strong,_,_,rise,prior,_,_,bound,_,_,lowerδ,supports⟩ := select ζ zd
  rw [map_at lengthMap ln,map_at prevMap pv] at rise
  obtain ⟨u,ut,ud,ua,uc,ue,cut,newTruth,_⟩ :=
    selected_bank_token stockRead pm lmLang language bb td qw (truth _ td) bound
  have widen (p) (pf : Rule5FreeInPrefix V Free p (V.succ k)) :
      Rule5FreeInPrefix V Free p (V.succ (V.succ k)) := fun i hi => (V.mem_succ _ _).mpr (.inl (pf _ hi))
  have same (p) (pf : Rule5FreeInPrefix V Free p (V.succ k)) :
      V.mem p (V.app Lang u) ↔ V.mem p (V.app Lq τ) := by
    rw [language _ _ _ ut ud ua,(agree _ td).1]
    exact ⟨fun y => ⟨y.1,pf⟩,fun y => ⟨y.1,widen _ pf⟩⟩
  have elastic := (rule5_selected_elastic_iff tables am ut qw ua newTruth).trans (tests_restrict same)
  have short (p) : V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p (V.succ k) := by
    rw [(agree _ td).2,cut]
    exact ⟨fun y => ⟨⟨y.1,widen _ y.2⟩,y.2⟩,fun y => ⟨y.1.1,y.2⟩⟩
  rw [map_at lengthMap ln,map_at subtypeMap sr] at prior
  obtain ⟨κ,wD,lt⟩ := prior _ lnn
  obtain ⟨prevD,pd,growth⟩ := (rise.resolve_left (fun a => ne a.1)).2
  have ex := native_rule6_claim65_exceeds cells pairs real ext lm sm len step ut ua wA ud wD lt
    oβ νr ηr low high newRank oldRank wC wT oldSat uc (pm.2 _ ut).2 newSat gm hm oldTruth
    newTruth fm old new
  refine ⟨τ,u,zt,td,ht,strong,supports,lowerδ,
    fun _ rm registration => minus_eq_lower rm (small _ td) (lowTruth _ td) registration,
    ut,ud,ua,ue,cut,short,ex,elastic,?_⟩
  rintro stock ⟨pkt,w,x,rp,frame⟩ reg reads st
  have dl := tower.ordinals oθ (below_top bθ) _ db
  have tl := tower.ordinals oθ (below_top bθ) _ ((ord_mem oθ bθ).1 _ db _ td)
  have tests := frame_tests reads largest dl tl kept inacc st
  have registered := (language _ _ _ ut ud ua mark).mpr ⟨reg,markFree⟩
  exact same_history_edge tables cells pairs real ext phase am pm hh stock rp frame ln pv lr wr sr xr
    nw lm wm sm len step om tm bm oldRead newRead xm ss sread ut ua wA ud wD lt pd growth
    oβ νr ηr low high newRank oldRank wC wT oldSat uc newSat gm hm oldTruth newTruth
    fm old new marked registered nodeRead node ((tests_restrict same).mpr tests)

/-- Choose the critical point with the signed lower type bank.
The full token and its free-slot restriction still use the upper
assignment. The exact code-level relativization is an explicit
conditional read. The final implication records the remaining tests. -/
theorem lower_cofinal_root_move
    (Atoms : GStarAtoms V)
    {PrevT LensT WordsT SubtypesT InputsT H Moves Payload Marks Ranked Length Prev Lens Words
      Subtypes Inputs rankX δ Codes Free Largest Inside Inacc Stretch
      Rank Lang Sats W Raw Names Pool F θ Tower SLow hist n prev lens words subtypes xs
      νL U S g Tree v mark : V.obj}
    (tables : Rule5DcpTables V Atoms.types δ Codes Atoms.domain Atoms.arity Payload Free Largest Inside Inacc Stretch Atoms.elastic)
    (roots : ∀ u, V.mem u Atoms.root ↔ V.mem u Atoms.types ∧
      RootRealized V V.omega V.empty V.one V.two Tree νL Rank Sats Lang Atoms.arity Payload u)
    (am : V.Map Atoms.arity Atoms.types V.omega) (pm : V.Map Payload Atoms.types (V.power Codes))
    (auth : ∀ v a b, Atoms.node v a b ↔ ActualPayloadNode V Payload Marks v a b)
    (lengthMap : V.Map Length H V.omega) (prevMap : V.Map Prev H PrevT)
    (lensMap : V.Map Lens H LensT) (wordMap : V.Map Words H WordsT)
    (subtypeMap : V.Map Subtypes H SubtypesT) (inputMap : V.Map Inputs H InputsT)
    (hh : V.mem hist H)
    (ln : V.atPair Length hist n) (pv : V.atPair Prev hist prev)
    (lr : V.atPair Lens hist lens) (wr : V.atPair Words hist words)
    (sr : V.atPair Subtypes hist subtypes) (xr : V.atPair Inputs hist xs)
    (nw : V.mem n V.omega) (xm : V.Map xs n Atoms.X)
    (sm : V.Map subtypes n Atoms.types)
    (prevOK : n ≠ V.empty → V.mem prev Atoms.types)
    (rank : V.atPair Rank (V.succ νL) U) (sat : V.atPair Sats (V.succ νL) S)
    (gm : V.Map g V.omega U) (treeSlot : V.atPair g V.empty Tree) (nuSlot : V.atPair g V.one νL)
    (stockRead : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) (V.app W δ) →
      V.mem (token V d a b) Atoms.types ∧ V.atPair Atoms.domain (token V d a b) d ∧
      V.atPair Atoms.arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (lmLang : V.Map Lang Atoms.types (V.power Codes))
    (langs : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d → V.atPair Atoms.arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ (V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W d) d p) ∧ Rule5FreeInPrefix V Free p a)
    (wood : Woodin V δ) (lev : levels V δ W)
    (oθ : V.Ordinal θ) (tower : levels V θ Tower)
    (scope : V.mem (V.succ νL) (V.succ θ)) (db : V.mem δ νL)
    (upper : U = V.app Tower (V.succ νL))
    (rankRead : V.atPair Rank νL (V.app Tower νL)) (lowSat : V.atPair Sats νL SLow)
    (treeLower : V.mem Tree (V.app Tower νL))
    (rawδ : V.mem Raw (V.app W δ)) (prod : V.Product Raw Names Codes)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (dm : V.Map Atoms.domain Atoms.types δ) (xd : V.mem rankX δ)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (marked : V.atPair Marks (V.ordered V.empty V.empty) mark)
    (markFree : Rule5FreeInPrefix V Free mark V.two)
    (nodeRead : V.atPair S mark g ↔ V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree)
    (node : V.mem (V.ordered v (V.ordered V.empty V.empty)) Tree) :
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V U δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula) ∧
    (∀ i, V.mem i V.one → ∃ y, V.mem y U ∧ V.mem (V.app g i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank νL (V.app Tower νL) ∧ V.atPair Sats νL SLow ∧
      NativePaddedDcpPrefix V (V.app Tower νL) V.omega V.empty V.one g a ∧
      (∀ i, V.mem i V.one → V.app a i = V.app g i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S g (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p V.one) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p V.one) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p V.one)) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S g (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app W δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ StrongBelow V δ Signed τ ∧
          (∀ j, V.mem j δ → ∃ α, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (V.succ (V.succ (V.succ α))) δ ∧ Strength V δ Signed τ (V.succ (V.succ (V.succ α)))) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          (∀ Relativize, V.Map Relativize (V.app Lq τ) (V.app Lq τ) →
            (∀ p, V.mem p (V.app Lq τ) → ∃ r, V.mem r (V.app Lq τ) ∧ V.atPair Relativize p r ∧
              (V.atPair S r g ↔ V.atPair SLow p a)) →
            ∃ M, MinusCut V (V.app Lq τ) Relativize (V.app Bq τ) M ∧ M = V.app Lower τ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u V.two ∧
          u = token V τ V.one (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p V.two) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p V.one) ∧
          V.mem u Atoms.root ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free V.one (V.app Lq τ) S g Largest Inside Inacc Stretch) ∧
          (V.mem (IITriple V V.empty V.empty u) Moves →
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n V.empty V.empty V.empty u w x V.empty) →
            V.mem mark (V.app L τ) →
            FrameReads V Free V.one (V.app Lq τ) S g Largest Inside Inacc U (V.app Tower νL) δ τ →
            Rule5RegisteredTest V Free V.one (V.app Lq τ) S g Stretch →
            V.atPair A hist (IITriple V V.empty V.empty u)) := by
  have qw : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have sm' : V.Map (V.app Subtypes hist) (V.app Length hist) Atoms.types := by
    rw [map_at subtypeMap sr,map_at lengthMap ln]
    exact sm
  have prev' : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Atoms.types := by
    rw [map_at lengthMap ln,map_at prevMap pv]
    exact prevOK
  have bθ := below_le oθ scope (at_top _ _)
  have wb := (ord_mem oθ bθ).1 _ db _ wood.1.2.1
  obtain ⟨_,incl,_,nat⟩ := native_moving_scope_bounds oθ tower scope wb
  have zl := nat _ V.laws.infinity.1.1
  have zu : V.mem V.empty U := upper.symm ▸ incl _ zl
  have kept : ∀ i, V.mem i V.one → V.mem (V.app g i) (V.app Tower νL) := by
    intro i hi
    rcases (V.mem_succ _ _).mp hi with hi | rfl
    · exact (V.laws.empty_spec _ hi).elim
    · rw [map_at gm treeSlot]
      exact treeLower
  obtain ⟨a,cutA,priorA,_⟩ := native_moving_dcp_assignment (V.omega_ord.1 _ qw)
    gm zl zu kept
  have incδ : V.sub (V.app W δ) U := by
    rw [upper,← tower.agree lev oθ (below_top (oθ.1 _ bθ _ db)) (at_top _ _)]
    exact tower.mono oθ scope (below_top db)
  have inacc := native_rank_inaccessible_true wood.1 lev incδ
  have largest : ∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula := by
    rw [upper]
    exact native_largest_formula_realized oθ tower scope
  have inside : ∀ i, V.mem i V.one → ∃ y, V.mem y U ∧ V.mem (V.app g i) y := by
    rw [upper]
    exact (native_inside_prefix_iff (q := V.one) (h := g) oθ tower scope).mpr kept
  obtain ⟨L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,ll,bb,full,truth,sub,pr,pc,ls,bs,agree,
    small,lowMap,lowTruth,rows,oldcut,tags,bank,select⟩ :=
    cofinal_lower_history S g SLow a wood lev rawδ prod names lengthMap hh dm sm' prev' xd freeLift qw
  have language : ∀ u d a, V.mem u Atoms.types → V.atPair Atoms.domain u d →
      V.atPair Atoms.arity u a → ∀ p, V.mem p (V.app Lang u) ↔
      V.mem p (V.app L d) ∧ Rule5FreeInPrefix V Free p a := by
    intro u d a ut ud ua p
    rw [full _ (pair_domain dm ud).2]
    exact langs _ _ _ ut ud ua p
  obtain ⟨A,phase,row⟩ := actual_original_phase_A Atoms (Moves := Moves)
    (Ranked := Ranked) (rankX := rankX) pm auth lengthMap prevMap lensMap wordMap subtypeMap inputMap
  refine ⟨A,phase,row _ hh,inacc,largest,inside,a,L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,rankRead,lowSat,cutA,priorA,ll,bb,full,truth,sub,pr,pc,ls,bs,
    agree,small,lowMap,lowTruth,rows,oldcut,tags,bank,?_⟩
  intro ζ zd
  obtain ⟨τ,_,zt,td,ht,strong,_,_,rise,prior,_,_,bound,_,_,lowerδ,supports⟩ := select ζ zd
  rw [map_at lengthMap ln,map_at prevMap pv] at rise
  obtain ⟨u,ut,ud,ua,uc,ue,cut,newTruth,_⟩ :=
    selected_bank_token stockRead pm lmLang language bb td qw (truth _ td) bound
  have widen (p) (pf : Rule5FreeInPrefix V Free p V.one) :
      Rule5FreeInPrefix V Free p V.two := fun i hi => (V.mem_succ _ _).mpr (.inl (pf _ hi))
  have same (p) (pf : Rule5FreeInPrefix V Free p V.one) :
      V.mem p (V.app Lang u) ↔ V.mem p (V.app Lq τ) := by
    rw [language _ _ _ ut ud ua,(agree _ td).1]
    exact ⟨fun y => ⟨y.1,pf⟩,fun y => ⟨y.1,widen _ pf⟩⟩
  have elastic := (rule5_selected_elastic_iff tables am ut qw ua newTruth).trans (tests_restrict same)
  have short (p) : V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p V.one := by
    rw [(agree _ td).2,cut]
    exact ⟨fun y => ⟨⟨y.1,widen _ y.2⟩,y.2⟩,fun y => ⟨y.1.1,y.2⟩⟩
  have root := (roots u).mpr ⟨ut,_,_,_,_,_,g,rfl,rank,sat,uc,(pm.2 _ ut).2,ua,gm,
    treeSlot,nuSlot,newTruth⟩
  refine ⟨τ,u,zt,td,ht,strong,supports,lowerδ,
    fun _ rm registration => minus_eq_lower rm (small _ td) (lowTruth _ td) registration,
    ut,ud,ua,ue,cut,short,root,elastic,?_⟩
  rintro stock ⟨pkt,w,x,rp,frame⟩ reg reads st
  have dl := tower.ordinals oθ (below_top bθ) _ db
  have tl := tower.ordinals oθ (below_top bθ) _ ((ord_mem oθ bθ).1 _ db _ td)
  have tests := frame_tests reads largest dl tl kept inacc st
  have member := (newTruth mark).mpr
    ⟨(language _ _ _ ut ud ua mark).mpr ⟨reg,markFree⟩,nodeRead.mpr node⟩
  have empty_map (X : V.obj) : V.Map V.empty V.empty X :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  apply (phase.2 _ _ hh stock).mpr
  exact ⟨pkt,n,V.empty,V.empty,V.empty,u,w,x,V.empty,_,prev,lens,words,subtypes,xs,
    rp,frame,ln,pv,lr,wr,sr,xr,rfl,rfl,nw,V.laws.infinity.1.1,empty_map V.omega,
    ut,ua,elastic.mpr tests,xm,empty_map Atoms.X,fun _ h0 => (V.laws.empty_spec _ h0).elim,
    ⟨_,_,mark,(pm.2 _ ut).2,rfl,marked,member⟩,⟨τ,ud,rise⟩,.inl ⟨rfl,root⟩⟩

end IU13B1.RankClock.Rule5
