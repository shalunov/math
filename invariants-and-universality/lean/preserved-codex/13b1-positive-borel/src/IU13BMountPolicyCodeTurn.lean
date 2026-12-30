import IU13BMountPolicyCodeExtracted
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

variable {Worlds νH τ ξ ψ : M.obj}

variable (p₀ : Policy e Clock νH) {r₀ : GStarRound M}
structure Turn (p₀ : Policy e Clock νH) (h : M.obj) (r : GStarRound M) : Prop where
  hist : M.mem h p₀.book.H
  active : M.mem (ready M h) p₀.reach
  date : r.n = M.app p₀.book.Length h
  pointer : M.mem r.l M.omega
  move : M.app p₀.first (ready M h) = offered M h r
  issued : M.mem (offered M h r) p₀.reach
  decrease : M.mem (M.app p₀.score (offered M h r)) (M.app p₀.score (ready M h))
  legal : GStarII e.atoms r M.two (M.app p₀.book.Prev h) (M.app p₀.book.Lens h)
    (M.app p₀.book.Words h) (M.app p₀.book.Subtypes h) (M.app p₀.book.Inputs h)

  actual : ExactAt e νH r.u

theorem Policy.choose (hh : M.mem h p₀.book.H) (hg : M.mem (ready M h) p₀.reach) :
    ∃ r : GStarRound M, Turn p₀ h r := by
  have q := p₀.scheme
  obtain ⟨yg,step,lt⟩ := q.policies.open_answer hg (q.graph.history hh).2
  obtain ⟨y,eq,hy⟩ := (q.graph.first hh (q.policies.exactG.1 _ yg)).mp step
  have ym := (q.key hy).2.1
  obtain ⟨r,_,rn,ey,law⟩ := (q.mount.rows _ hh _ ym).mp hy
  obtain ⟨l,k,t,u,ty,lw,_⟩ := (q.mount.moves _).mp ym
  have el := (ordered_inj (M := M) (ey.symm.trans ty)).1
  rw [ey] at eq
  rw [eq] at yg lt
  obtain ⟨legal,actual⟩ := (p₀.guard.legal p₀.filter r).mp law
  exact ⟨r,hh,hg,rn,el.symm ▸ lw,eq,yg,lt,legal,actual⟩

theorem Policy.initial_turn :
    ∃ r : GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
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


end NodeCode
end Policies
end Arena
end IU13B1.Neeman
