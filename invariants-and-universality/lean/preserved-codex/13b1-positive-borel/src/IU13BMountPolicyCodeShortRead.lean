import IU13BMountPolicyCodeShortProjection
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

def CommonRows (a₀ : Materials M δ W θ Tower νL Pool Par) (β α d i q p C₀ x C B : M.obj) :=
  let U := M.app Tower (M.succ β)
  ∃ t₃ t₄ t₅ t₆ t₇ Raw F S,
    M.mem t₃ M.omega ∧ M.mem t₄ M.omega ∧ M.mem t₅ M.omega ∧ M.mem t₆ M.omega ∧ M.mem t₇ M.omega ∧
    Numerals M U M.empty M.one M.two t₃ t₄ t₅ t₆ t₇ ∧
    M.mem Raw U ∧ M.mem F U ∧ M.mem S U ∧ M.mem C₀ U ∧ M.mem x U ∧ M.mem C U ∧ M.mem B U ∧
    Rule5.Scope.Parse M U M.omega (M.power a₀.PP) (Rule5.Frame.child M) (Rule5.Frame.masks M) Raw ∧
    FreeGrammar M U M.omega t₅ t₆ t₇ Raw a₀.var F ∧
    SameRows M U (M.app Tower β) (M.app W α) M.omega M.empty M.one M.two t₃ t₄ t₅ t₆ t₇
      Par a₀.var a₀.main δ Raw F a₀.enc q p S d (M.app W d) i (M.app W i) C₀ x C B

def ShortRead (a₀ : Materials M δ W θ Tower νL Pool Par) (β α d i q E p : M.obj) :=
  ∃ P T c j C₀ x C B,
    ShortMap M (M.app Tower (M.succ β)) δ W d α E P T c j ∧
    CommonRows a₀ β α d i q p C₀ x C B ∧ M.mem x (M.power (M.app W α)) ∧
    M.sub B C ∧ ∀ z, M.mem z C → (M.mem z B ↔ M.mem z (M.app j x))

theorem Extracted.short_read (it : Extracted a₀ β g q d i α E t p)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) :
    ShortRead a₀ β α d i q E p := by
  obtain ⟨two,tw,l,lw,m,mw,n,nw,o,ow,r,rw,num,_,da,_,ad,_,_,Vd,_,Vi,_,Raw,ru,F,fu,S,su,
    C₀,cu,x,xu,C,vu,B,bu,sd,si,parse,grammar,rows,proj⟩ := it.examined
  have tr := a₀.lev.trans a₀.ord bt
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have eq := two_label tr (inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages)) tw num.2.2.1
  have vd := Materials.identify_small (a₀ := a₀) bt db (a₀.inc.1.1.1 _ ad _ da) sd
  have vi := Materials.identify_small (a₀ := a₀) bt db it.id si
  subst Vd Vi two
  obtain ⟨P,T,c,j,short,mem,sub,proj'⟩ := lift_projection a₀.inc a₀.stages tr inc ad proj
  exact ⟨P,T,c,j,C₀,x,C,B,short,⟨l,m,n,o,r,Raw,F,S,lw,mw,nw,ow,rw,num,ru,fu,su,cu,xu,vu,bu,
    parse,grammar,rows⟩,mem,sub,proj'⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
