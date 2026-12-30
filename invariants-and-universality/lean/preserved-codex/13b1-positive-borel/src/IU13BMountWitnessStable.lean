import IU13BMountWitnessKey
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

def Stable (a₀ : Materials M δ W θ Tower νL Pool Par) :=
  ∀ d, M.mem d δ → Inaccessible M d → M.mem a₀.var (M.app W d)

theorem stable_materials (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal θ) (tower : levels M θ Tower)
    (bt : M.mem (M.succ νL) (M.succ θ)) (db : M.mem δ νL)
    (pool : M.sub (M.app W δ) Pool) (parδ : M.mem Par (M.app W δ)) :
    ∃ a : Materials M δ W θ Tower νL Pool Par, Stable a := by
  obtain ⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sy,rf,fn,_,book,gl,_,vd,ed,prod,lift,dec,_,first,_⟩ := syntax_stock inc lev pool parδ
  obtain ⟨sats,bound,sm,ev⟩ := frozen_global_bank sy prod dec tower Par var glob
  obtain ⟨win,req,marks,worlds,reg⟩ := all_ranks inc lev o tower bt db sy rf fn pool book gl prod
    lift dec (sm.2 _ bt).2 (fun _ _ b _ => ev _ _ b)
  obtain ⟨largest,inside,inacc,stretch,tables⟩ :=
    registries_exist inc lev o tower bt db sy book parδ vd ed codes free (M.app sats (M.succ νL))
  exact ⟨⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sats,bound,win,req,marks,largest,inside,inacc,stretch,inc,lev,o,tower,bt,db,
    sy,rf,fn,pool,book,gl,parδ,vd,ed,prod,lift,dec,sm,ev,worlds,reg,tables⟩,fun x xd ix => (first x xd ix).1⟩


theorem fixed_key {a₁ : Materials M δ W θ Tower νL Pool M.empty}
    (stable : Stable a₁) (dd : M.mem d δ) (inc : Inaccessible M d) (qw : M.mem q M.omega) :
    M.mem (key a₁ q) (M.app W d) := by
  obtain ⟨Y,lev⟩ := a₁.stages.restrict a₁.inc.1.1 dd
  have vm := stable d dd inc
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top dd) (at_top _ _)] at vm ⊢
  exact key_mem a₁ inc lev (lev.ordinals inc.1.1 (at_top _ _) _
    (inc.1.1.1 _ inc.2.1 _ M.laws.infinity.1.1)) vm qw

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
