import IU13BMountPolicyCodeColors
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

variable {μ ν D₀ D₁ νL νH Worlds Lang Payload : M.obj}

theorem twins (inc : Inaccessible M δ) (lev : levels M δ W) (Worlds Γ : M.obj) :
    ∃ θ Tower νL νH, ∃ a₀ : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.mem Worlds (M.app Tower νL) ∧ M.mem (M.succ (triple M νL)) νH ∧
      M.mem (M.succ νH) (M.succ θ) ∧ AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH := by
  have pool : M.sub (M.app W δ) (M.app W δ) := fun _ h => h
  have parδ := lev.ordinals inc.1.1 (at_top _ _) _ (inc.1.1.1 _ inc.2.1 _ M.laws.infinity.1.1)
  obtain ⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sy,rf,fn,_,book,gl,_,vd,ed,prod,lift,dec,_,_,_⟩ := syntax_stock inc lev pool parδ
  obtain ⟨D,desc⟩ := descriptions M Worlds Γ codes
  obtain ⟨ν,old,H,o,v,bt,dv,mem⟩ := Arena.above inc.1.1 Worlds
  have no := below_le o bt (at_top _ _)
  have vo := ord_mem o no
  obtain ⟨μ,d,θ,dm,di,reg,sm,ot⟩ := color_room o (M.power D)
  have nt := reg.1.1.1 _ ot _ no
  have wt := reg.1.1.1 _ nt _ (vo.1 _ dv _ inc.2.1)
  obtain ⟨Tower,h⟩ := levels.exists_of_ordinal reg.1.1
  obtain ⟨sats,bound,ms,ev⟩ := frozen_global_bank sy prod dec h M.empty var glob
  obtain ⟨νL,νH,vl,lt,lr,rt,ag⟩ := matched reg wt sm dm di desc nt Tower sats
  have step := regular_limit reg wt
  have b := below_top (step _ lt)
  have db := (ord_mem reg.1.1 lt).1 _ vl _ dv
  have cap := h.mono reg.1.1 (below_top lt) vl Worlds
  rw [h.agree v reg.1.1 (below_top ot) (below_top no)] at cap
  obtain ⟨win,req,marks,worlds,rr⟩ := all_ranks inc lev reg.1.1 h b db sy rf fn pool book gl prod
    lift dec (ms.2 _ b).2 (fun _ _ i _ => ev _ _ i)
  obtain ⟨largest,inside,inacc,stretch,tables⟩ :=
    registries_exist inc lev reg.1.1 h b db sy book parδ vd ed codes free (M.app sats (M.succ νL))
  exact ⟨θ,Tower,νL,νH,⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sats,bound,win,req,marks,largest,inside,inacc,stretch,inc,lev,reg.1.1,h,b,db,
    sy,rf,fn,pool,book,gl,parδ,vd,ed,prod,lift,dec,ms,ev,worlds,rr,tables⟩,
    cap mem,lr,below_top (step _ rt),ag⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
