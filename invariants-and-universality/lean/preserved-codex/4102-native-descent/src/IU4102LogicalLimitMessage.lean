import IU4102LogicalPathRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def MessageSymbolAt (L i Slots p n x : V) : Prop :=
  ∃ r f d, rel L i n r ∧ val Slots r f ∧ val p n d ∧ val f d x

def messageSymbolAtF (L i Slots p n x : Nat) : F :=
  ex <| ex <| ex <| both (relF (L+3) (i+3) (n+3) 2) <|
    both (valF (Slots+3) 2 1) <| both (valF (p+3) (n+3) 0) (valF 1 0 (x+3))

theorem messageSymbolAtS (s : Nat → V) (L i Slots p n x : Nat) :
    sat (messageSymbolAtF L i Slots p n x) s ↔ MessageSymbolAt
      (s L) (s i) (s Slots) (s p) (s n) (s x) := by
  simp only [messageSymbolAtF,MessageSymbolAt,exS,andS,relS,valS,push]

/-- Read the whole physical message using the real logical symbol
rosters along its scheduled rungs, retaining blank and header
symbols just as at the ordinary terms. -/
theorem actualMessageSymbols (H : ZF V) {w a L C Slots i p : V}
    (lad : ladder w a L) (dom : ∀ n, LadderDomain L i n ↔ n ∈ w)
    (gs : fam Slots (el i)) (typedS : ∀ r f, val Slots r f → RankedRoster w C r f)
    (gp : maps p w w) :
    ∃ F', fam F' (el w) ∧ ∀ n x, val F' n x ↔ n ∈ w ∧ MessageSymbolAt L i Slots p n x := by
  refine makeGraph H ⟨w,fun _ => Iff.rfl⟩ (MessageSymbolAt L i Slots p)
    (ex (both (pairF 1 2 0) (messageSymbolAtF 3 4 5 6 2 0)))
    (push L (push i (push Slots fun _ => p))) (by intros; simp only [exS,andS,pairS,messageSymbolAtS,push])
    (fun _ _ _ _ => trivial) ?_
  intro n nw
  obtain ⟨r,nr⟩ := (dom n).mpr nw
  obtain ⟨f,rf⟩ := total gs (ladderRankBelow lad nr)
  obtain ⟨d,nd⟩ := total gp nw
  obtain ⟨x,dx⟩ := total (typedS r f rf) (typed gp nd).2
  refine ⟨x,fun y => ⟨?_,fun e => ⟨r,f,d,nr,rf,nd,e.symm ▸ dx⟩⟩⟩
  rintro ⟨r',f',d',nr',rf',nd',dy⟩
  have e := ladderRankUnique lad nr' nr
  subst r'
  have e := unique gs rf' rf
  have e' := unique gp nd' nd
  subst f'; subst d'
  exact unique (typedS r f rf) dy dx

structure LogicalMessageRead (w L W C E D J Slots i p F' : V) : Prop where
  family : fam F' (el w)
  meaning : ∀ n x, val F' n x ↔ n ∈ w ∧ MessageSymbolAt L i Slots p n x
  realized : ∀ n x, val F' n x → ∃ r, LogicalRungRead w L W C E D J i p n r x

theorem logicalRungReadRank {w L W C E D J i p n r x : V}
    (h : LogicalRungRead w L W C E D J i p n r x) : rel L i n r := by
  obtain ⟨_,_,_,_,_,_,_,nr,_⟩ := h.data
  exact nr

/-- Compare the fully realized logical path messages by their
literal original class-valued symbols at each rung. This uses
the proved physical path comparison, so matching local symbols
does not incorrectly ignore the path's parent fields. -/
theorem actualLogicalLimitMessageKernel (H : ZF V)
    {w a L C E Q W A G K M P D D' J J' i R S p q f g Slots Slots' F' F'' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) (layout : RawAddressLayout w a L W P)
    (readParent : ∀ r B k t m, val P r B →
      (ParentCoord B k t m ↔ PhysicalParent w a L W r k t m))
    (ia : i ∈ a) (li : lim i) (rungs : ∀ n r, rel L i n r → ∃ j, succ j r)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (tags : ∀ r x y, val G r x → val K r y → BinaryRankTags C E r x y)
    (gG : fam G (fun r => le r a)) (gK : fam K (fun r => le r a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (left : RawEvaluation w C a L W A G K M P D J)
    (right : RawEvaluation w C a L W A G K M P D' J')
    (data : RawAddressData w a D) (data' : RawAddressData w a D')
    (pr : past J i R) (ps : past J' i S)
    (out : PathOutput w L W R i p f) (out' : PathOutput w L W S i q g)
    (cf : row C i f) (cg : row C i g) (gp : maps p w w) (gq : maps q w w)
    (msg : LogicalMessageRead w L W C E D J Slots i p F')
    (msg' : LogicalMessageRead w L W C E D' J' Slots' i q F'') :
    rel E i f g ↔ (∀ n, n ∈ w → RungAgreement L E i F' F'' n) := by
  have raw := actualRawPathMaskKernel H hw ha lad tw space layout readParent ia li rungs gA tA tags gG gK eM
    left right data data' pr ps out out' cf cg
  refine raw.trans ?_
  have rung (n : V) (nw : n ∈ w) : RawMaskAgreeAt w L W E D D' J J' i p q n ↔
      RungAgreement L E i F' F'' n := by
    obtain ⟨x,nx⟩ := total msg.family nw
    obtain ⟨y,ny⟩ := total msg'.family nw
    obtain ⟨r,o⟩ := msg.realized n x nx
    obtain ⟨r',o'⟩ := msg'.realized n y ny
    have nr := logicalRungReadRank o
    have e := ladderRankUnique lad (logicalRungReadRank o') nr
    subst r'
    have ra : le r a := .inl (ha.1 i ia r (ladderRankBelow lad nr))
    exact (actualLogicalRungKernel H hw ha lad tw (layout.words i ia li) ra nw gp gq data data'
      left.1 right.1 o o').trans (rungAgreementAt (E := E) lad msg.family msg'.family nr nx ny).symm
  exact ⟨fun h n nw => (rung n nw).mp (h n nw),fun h n nw => (rung n nw).mpr (h n nw)⟩

end IU4102.Native
