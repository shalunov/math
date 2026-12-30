import IU13BNativeRule5ParseUnique
import IU13BNativeRule5ParseEvaluation
import IU13BNativeRule5RegisterFrameNames

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark
variable {V : ZFCModel.{0}}

/-- The actual bounded parser, free relation, finite dictionaries and
the Cartesian packet stock can be selected together. The bounded
grammar and packets clauses hold for every transitive ambient rank
extending Vδ and every lower universe containing Vδ. -/
theorem parser_registry {δ H EncName Pool : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (en : V.Map EncName V.omega V.omega) (pool : V.sub (V.app H δ) Pool) (Var : V.obj) :
    ∃ P Raw F Names Codes Free, Frame.Syntax V P Raw ∧ RawFree V Raw Var F ∧
      FiniteNames V EncName Pool Names ∧ V.Product Raw Names Codes ∧
      (∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
        V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i) ∧
      V.mem (V.power P) (V.app H δ) ∧ V.mem (Frame.child V) (V.app H δ) ∧
      V.mem (Frame.masks V) (V.app H δ) ∧ V.mem Raw (V.app H δ) ∧ V.mem F (V.app H δ) ∧
      ∀ U, V.isTrans U → V.sub (V.app H δ) U →
        Parse V U V.omega (V.power P) (Frame.child V) (Frame.masks V) Raw ∧
        FreeGrammar V U V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F ∧
        ∀ Low, V.sub (V.app H δ) Low → ∀ t, V.mem t δ → ∀ q L C,
          (∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app H t) t p) →
          (∀ p, V.mem p C ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) →
          Packets V U V.omega Low EncName t (V.app H t) Raw F q C := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨Raw,sy⟩ := parse_raw_stock V p
  obtain ⟨F,f⟩ := raw_free_exists V Raw Var
  obtain ⟨N,stock⟩ := finite_names_stock V Pool en
  obtain ⟨C,prod⟩ := V.cartesian Raw N
  obtain ⟨Free,lift⟩ := packet_free_relation (F:=F) prod
  obtain ⟨pow,child,masks⟩ := parse_bounds d h sy
  have raw := parse_raw_rank d h sy
  refine ⟨P,Raw,F,N,C,Free,sy,f,stock,prod,lift,pow,child,masks,raw,
    raw_free_rank d h raw f,?_⟩
  intro U tr inc
  obtain ⟨_,_,_,_,_,parse,gr⟩ := parse_and_free d h tr inc sy f
  refine ⟨parse,gr,?_⟩
  intro Low low t td q L A full cut
  have power := tr _ (inc _ (rank_power_mem d h (rank_omega_mem d h)))
  refine packets_of_cut tr power stock en ?_ prod lift full cut
  intro x hx
  have xd := hx.elim (h.mono d.1.1 (at_top _ _) td x)
    (fun eq => eq.symm ▸ h.ordinals d.1.1 (at_top _ _) _ td)
  exact ⟨pool _ xd,low _ xd⟩

/-- The singleton packet for t uses only its local address. All other
name reads are global δ. The compiled rows refer to the same S. -/
theorem rows_at {δ W θ Tower β EncName Pool Names Var Global Raw P F Par S t z l u k : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β) (td : V.mem t δ)
    (sy : Frame.Syntax V P Raw) (free : RawFree V Raw Var F)
    (stock : FiniteNames V EncName Pool Names)
    (pool : V.sub (V.app W δ) Pool) (lw : V.mem l V.omega)
    (slot : V.atPair EncName l z)
    (gl : ∀ j x, V.atPair Global j x ↔ j = u ∧ x = δ)
    (ident : Frame.Identity V k)
    (direct : DirectTarski V (V.app Tower (V.succ β)) (V.app Tower (V.succ β))
      V.two (derivedTag V 3) (derivedTag V 4) (derivedTag V 5) (derivedTag V 6) (derivedTag V 7)
      Par Var Global Raw Names S) :
    Frame.Rows V P Raw k (V.app Tower (V.succ β)) S F (names V z t) Var Global := by
  have tr := w.trans o bt
  have inc : V.sub (V.app W δ) (V.app Tower (V.succ β)) := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  have tx := lev.ordinals d.1.1 (at_top _ _) _ td
  have nm := stock.singleton lw slot (pool _ tx)
  refine rows_of_direct sy ident tr (tr _ (inc _ (parse_raw_rank d lev sy))) direct nm free ?_
  intro a x h
  rcases h with h|h
  · exact (name_read.mp h).2.symm ▸ inc _ tx
  · exact ((gl _ _).mp h).2.symm ▸ w.ordinals o bt _ (below_top db)

end IU13B1.RankClock.Rule5.Scope
