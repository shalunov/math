import IU13BMountWitnessWide
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}
theorem select_wide (inc : Inaccessible M δ) (lev : levels M δ W) (Worlds Γ : M.obj) :
    ∃ θ Tower νL νH, ∃ a₀ : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      Stable a₀ ∧ M.Cofinality θ θ ∧ M.mem δ θ ∧ M.mem Worlds (M.app Tower νL) ∧
      M.mem (nativeRankFour M (M.succ (triple M νL))) νH ∧
      M.mem (M.succ νH) (M.succ θ) ∧ AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH := by
  have pool : M.sub (M.app W δ) (M.app W δ) := fun _ h => h
  have parδ := lev.ordinals inc.1.1 (at_top _ _) _ (inc.1.1.1 _ inc.2.1 _ M.laws.infinity.1.1)
  obtain ⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sy,rf,fn,_,book,gl,_,vd,ed,prod,lift,dec,_,first,_⟩ := syntax_stock inc lev pool parδ
  obtain ⟨D,desc⟩ := descriptions M Worlds Γ codes
  obtain ⟨ν,old,H,o,v,bt,dv,mem⟩ := Arena.above inc.1.1 Worlds
  have no := below_le o bt (at_top _ _)
  have vo := ord_mem o no
  obtain ⟨μ,d,θ,dm,di,reg,sm,ot⟩ := color_room o (M.power D)
  have nt := reg.1.1.1 _ ot _ no
  have wt := reg.1.1.1 _ nt _ (vo.1 _ dv _ inc.2.1)
  obtain ⟨Tower,h⟩ := levels.exists_of_ordinal reg.1.1
  obtain ⟨sats,bound,ms,ev⟩ := frozen_global_bank sy prod dec h M.empty var glob
  obtain ⟨νL,νH,vl,lt,lr,rt,ag⟩ := wide_match reg wt sm dm di desc nt Tower sats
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
    fun x xd ix => (first x xd ix).1,reg,reg.1.1.1 _ lt _ db,cap mem,lr,below_top (step _ rt),ag⟩


end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
