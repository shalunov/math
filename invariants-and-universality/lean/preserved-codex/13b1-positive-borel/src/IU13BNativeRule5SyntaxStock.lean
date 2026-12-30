import IU13BNativeRule5NodeRegistration
import IU13BNativeRule5ParseRegistry

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark

/-- Fix the raw syntax, finite names, packet product, free-variable
relation, decoders and global parameter before choosing a tree or clock.
The same addresses work at every inaccessible τ below δ. -/
theorem syntax_stock {δ H Pool Par : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (pool : V.sub (V.app H δ) Pool) (prδ : V.mem Par (V.app H δ)) :
    ∃ P Raw F EncName Names Var namedδ Global Codes Free EL ER ML MR Mk Fl Fr Bdy,
      Frame.Syntax V P Raw ∧ RawFree V Raw Var F ∧
      FiniteNames V EncName Pool Names ∧ V.sub (V.app H δ) Pool ∧
      AddressBook V EncName Var namedδ ∧
      (∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ) ∧
      V.mem Par (V.app H δ) ∧ V.mem Var (V.app H δ) ∧ V.mem EncName (V.app H δ) ∧
      V.Product Raw Names Codes ∧
      (∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
        V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i) ∧
      RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy ∧
      V.mem Raw (V.app H δ) ∧
      (∀ τ, V.mem τ δ → Inaccessible V τ →
        V.mem Var (V.app H τ) ∧ V.mem EncName (V.app H τ)) ∧
      ∀ T Clock, ∃ Marks,
        NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨Raw,sy⟩ := parse_raw_stock V p
  obtain ⟨EncName,Var,namedδ,book,es,vs⟩ := allocate_address_book p
  let Global := HistoryMark.names V namedδ δ
  have gl (i x) : V.atPair Global i x ↔ i = namedδ ∧ x = δ := HistoryMark.name_read
  obtain ⟨F,free⟩ := raw_free_exists V Raw Var
  obtain ⟨Names,finite⟩ := finite_names_stock V Pool book.enc
  obtain ⟨Codes,prod⟩ := V.cartesian Raw Names
  obtain ⟨Free,lift⟩ := packet_free_relation (F:=F) prod
  obtain ⟨EL,ER,ML,MR,Mk,Fl,Fr,Bdy,rd⟩ := raw_decoders_exist V Raw
  have rank {τ W} (a : Inaccessible V τ) (w : levels V τ W) :
      V.mem Var (V.app W τ) ∧ V.mem EncName (V.app W τ) := by
    have ωr := rank_omega_mem a w
    have pr := limit_rank_product_object a w ωr ωr p
    exact ⟨rank_subset_mem w pr vs,rank_subset_mem w pr es⟩
  refine ⟨P,Raw,F,EncName,Names,Var,namedδ,Global,Codes,Free,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    sy,free,finite,pool,book,gl,prδ,(rank d h).1,(rank d h).2,prod,lift,rd,parse_raw_rank d h sy,
    ?_,fun T Clock => node_registration book gl sy free rd T Clock Codes⟩
  intro τ td a
  obtain ⟨W,w⟩ := h.restrict d.1.1 td
  rw [h.agree w d.1.1 (below_top td) (at_top _ _)]
  exact rank a w

end IU13B1.RankClock.Rule5.Scope
