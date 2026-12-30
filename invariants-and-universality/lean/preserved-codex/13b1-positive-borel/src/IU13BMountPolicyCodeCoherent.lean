import IU13BMountPolicyCodeChosenBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

def OfferedAt (e : Equipped a₀ Tree Subtype High Cap) (A E : M.obj) : GStarAtoms M :=
  {(e.selected A).atoms with elastic := E}

theorem Equipped.certified (wood : Woodin M δ) (bt : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i q → M.mem (M.app g i) (M.app Tower β)) (zd : M.mem z δ) :
    ∃ d u, M.mem z d ∧ M.mem d δ ∧ Inaccessible M d ∧ M.mem u e.atoms.types ∧
      M.atPair e.atoms.domain u d ∧ M.atPair e.atoms.arity u (M.succ q) ∧
      u = Rule5.token M d q (M.app e.payload u) ∧
      typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) ∧
      M.mem u e.atoms.elastic ∧ Everywhere e u ∧ BankIssue a₀ β g q d := by
  obtain ⟨d,zd,dd,ina,pd,vd,ed,bank⟩ := e.bank_issue wood bt db qw gm kept zd
  obtain ⟨u,ut,ud,ua,form,truth⟩ := e.at_domain wood dd qw (M.app a₀.sats (M.succ β)) g
  obtain ⟨el,all⟩ := e.chosen_bank bt db qw gm ina pd vd ed bank ut ud ua truth
  exact ⟨d,u,zd,dd,ina,ut,ud,ua,form,truth,el,all,bank⟩

structure Gate (e : Equipped a₀ Tree Subtype High Cap) (νH E : M.obj) : Prop where
  bound : M.mem (M.succ νH) (M.succ θ)
  gap : M.mem (M.succ (triple M νL)) νH
  above : M.mem δ νH
  accepts : Restriction e νH E

theorem Equipped.gate (gap : M.mem (M.succ (triple M νL)) νH)
    (bt : M.mem (M.succ νH) (M.succ θ)) : ∃ E, Gate e νH E := by
  have o := ord_mem a₀.ord (below_le a₀.ord bt (at_top _ _))
  have dh := o.1 _ gap _ (below_top (below_top (below_top (below_top a₀.high))))
  obtain ⟨E,s⟩ := e.restriction bt dh
  exact ⟨E,bt,gap,dh,s⟩

variable {e} in
theorem Gate.legal (gate : Gate e νH E) (A : M.obj) (r : GStarRound M) :
    GStarII (OfferedAt e A E) r a f g h x y ↔
      GStarII e.atoms r a f g h x y ∧ ExactAt e νH r.u := by
  constructor
  · rintro ⟨n,k,t,u,c,s,w⟩
    exact ⟨⟨n,k,t,u,c,((gate.accepts _).mp s).1,w⟩,((gate.accepts _).mp s).2⟩
  rintro ⟨⟨n,k,t,u,c,s,w⟩,ex⟩
  exact ⟨n,k,t,u,c,(gate.accepts _).mpr ⟨s,ex⟩,w⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
