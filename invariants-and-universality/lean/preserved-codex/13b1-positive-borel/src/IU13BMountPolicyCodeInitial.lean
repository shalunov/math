import IU13BMountPolicyCodeAction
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

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {η bank : M.obj}

variable (p₀ : Start e Clock) {r₀ : GStarRound M}

abbrev origin (M : ZFCModel.{0}) := M.ordered M.empty M.empty

theorem Start.initial_action :
    ∃ r : GStarRound M, Action p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
      r.s = M.empty ∧ r.t = M.empty ∧ M.mem r.u e.atoms.root ∧ M.mem r.u e.atoms.elastic ∧
      ∃ d, M.atPair e.atoms.domain r.u d ∧ M.mem M.two d := by
  obtain ⟨r,a⟩ := p₀.choose p₀.initial p₀.beginAt
  have dn := (ordered_inj (M := M) (p₀.scheme.mount.decode _ p₀.initial).2).1
  have rn := a.date.trans dn.symm
  obtain ⟨_,_,tm,_,_,el,_,sm,fits,_,⟨d,dom,high⟩,last⟩ := a.legal
  have ke : r.k = M.empty := M.laws.ext _ _ fun i =>
    ⟨fun ik => rn ▸ (fits _ ik).1,fun ie => (M.laws.empty_spec _ ie).elim⟩
  have nil y D (m : M.Map y r.k D) : y = M.empty := M.laws.ext _ _ fun z => by
    constructor
    · intro h
      obtain ⟨_,ik,_⟩ := m.1 _ h
      exact (M.laws.empty_spec _ (ke ▸ ik)).elim
    exact fun h => (M.laws.empty_spec _ h).elim
  exact ⟨r,a,rn,ke,nil _ _ sm,nil _ _ tm,(last.resolve_right fun v => v.1 ke).2,
    el,d,dom,(high.resolve_right fun v => v.1 rn).2⟩

theorem Start.initial_rank :
    ∃ u d g, M.mem M.two d ∧ M.atPair e.atoms.domain u d ∧ M.atPair e.atoms.arity u M.two ∧
      M.mem u e.atoms.elastic ∧ M.mem u e.atoms.root ∧
      M.app p₀.first (ready M (origin M)) = M.ordered M.one
        (M.ordered (origin M) (IITriple M g M.empty u)) ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree M.empty M.empty u νL := by
  obtain ⟨r,a,_,_,_,te,rt,el,d,dom,dt⟩ := p₀.initial_action
  obtain ⟨_,_,_,_,_,_,g,eq,rk,st,lm,pm,ar,gm,tree,top,truth⟩ := (e.root _).mp rt
  refine ⟨r.u,d,r.l,dt,dom,ar,el,rt,?_,_,_,_,_,_,g,eq,rk,st,lm,pm,gm,
    slots_iff.mpr ⟨tree,fun _ _ h => (M.laws.empty_spec _ h).elim,top⟩,truth⟩
  rw [a.move]
  unfold offered
  rw [te]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
