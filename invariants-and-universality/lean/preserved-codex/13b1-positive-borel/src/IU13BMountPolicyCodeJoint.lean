import IU13BMountPolicyCodeShortRead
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

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

def Joint (a₀ : Materials M δ W θ Tower νL Pool Par) (β α d i q p C₀ x C B : M.obj) :=
  let U := M.app Tower (M.succ β)
  ∃ F S, M.mem S U ∧ M.mem C₀ U ∧ M.mem x U ∧ M.mem C U ∧ M.mem B U ∧
    FreeEquation M a₀.rawStock a₀.var F ∧
    SameRows M U (M.app Tower β) (M.app W α) M.omega M.empty M.one M.two
      (tag M 3) (tag M 4) (tag M 5) (tag M 6) (tag M 7)
      Par a₀.var a₀.main δ a₀.rawStock F a₀.enc q p S d (M.app W d) i (M.app W i) C₀ x C B

theorem CommonRows.joint (rows : CommonRows a₀ β α d i q p C₀ x C B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) :
    Joint a₀ β α d i q p C₀ x C B := by
  obtain ⟨l,m,n,o,r,Raw,F,S,lw,mw,nw,ow,rw,num,ru,_,su,cu,xu,vu,bu,parse,grammar,common⟩ := rows
  have tr := a₀.lev.trans a₀.ord bt
  have inc : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have ow' := tr _ (inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages))
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨_,_,_,e₃,e₄,e₅,e₆,e₇⟩ := num
  have a := (parser_next_iff tr (ow' _ tw) (ow' _ lw)).mp e₃
  have b := (parser_next_iff tr (ow' _ lw) (ow' _ mw)).mp e₄
  have c := (parser_next_iff tr (ow' _ mw) (ow' _ nw)).mp e₅
  have u := (parser_next_iff tr (ow' _ nw) (ow' _ ow)).mp e₆
  have v := (parser_next_iff tr (ow' _ ow) (ow' _ rw)).mp e₇
  have eq := parse_unique tr (inc _ (parse_raw_rank a₀.inc a₀.stages a₀.sy)) ru a₀.sy parse
  subst r o n m l Raw
  exact ⟨F,S,su,cu,xu,vu,bu,(free_grammar_iff tr (tr _ ru) ow').mp grammar,common⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
