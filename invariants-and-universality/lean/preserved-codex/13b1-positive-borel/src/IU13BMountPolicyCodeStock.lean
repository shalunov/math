import IU13BMountPolicyCodeRanks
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

structure Materials (M : ZFCModel.{0}) (δ W θ Tower νL Pool Par : M.obj) where
  PP : M.obj
  rawStock : M.obj
  F : M.obj
  enc : M.obj
  names : M.obj
  var : M.obj
  main : M.obj
  glob : M.obj
  codes : M.obj
  free : M.obj
  el : M.obj
  er : M.obj
  ml : M.obj
  mr : M.obj
  mkTag : M.obj
  fl : M.obj
  fr : M.obj
  bd : M.obj
  sats : M.obj
  bound : M.obj
  pairs : M.obj
  requests : M.obj
  marks : M.obj
  largest : M.obj
  inside : M.obj
  inacc : M.obj
  stretch : M.obj
  inc : Inaccessible M δ
  stages : levels M δ W
  ord : M.Ordinal θ
  lev : levels M θ Tower
  anchor : M.mem (M.succ νL) (M.succ θ)
  high : M.mem δ νL
  sy : Rule5.Frame.Syntax M PP rawStock
  rawFree : RawFree M rawStock var F
  finite : FiniteNames M enc Pool names
  pool : M.sub (M.app W δ) Pool
  addr : AddressBook M enc var main
  gl : ∀ j x, M.atPair glob j x ↔ j = main ∧ x = δ
  parδ : M.mem Par (M.app W δ)
  varδ : M.mem var (M.app W δ)
  encδ : M.mem enc (M.app W δ)
  prod : M.Product rawStock names codes
  lift : ∀ c m, M.mem c rawStock → M.mem m names → ∀ i,
    M.atPair free (M.ordered c m) i ↔ M.mem i M.omega ∧ M.atPair F c i
  dec : RawDecoders M rawStock el er ml mr mkTag fl fr bd
  satMap : M.Map sats (M.succ θ) bound
  ev : ∀ ν S, M.mem ν (M.succ θ) → M.atPair sats ν S →
    FrozenGlobal M (M.app Tower ν) codes el er ml mr mkTag Par var glob fl fr bd S
  atRank : ∀ U S, M.atPair pairs U S ↔ ∃ β, M.mem (M.succ β) (M.succ θ) ∧ M.mem δ β ∧
    M.atPair sats (M.succ β) S ∧ U = M.app Tower (M.succ β)
  reg : Registry M rawStock free (M.app enc M.empty) pairs codes requests marks
  tables : Registries M δ W (M.app Tower (M.succ νL)) (M.app Tower νL) PP Par var enc
    main codes free (M.app sats (M.succ νL)) largest inside inacc stretch

theorem materials (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal θ) (tower : levels M θ Tower)
    (bt : M.mem (M.succ νL) (M.succ θ)) (db : M.mem δ νL)
    (pool : M.sub (M.app W δ) Pool) (parδ : M.mem Par (M.app W δ)) :
    Nonempty (Materials M δ W θ Tower νL Pool Par) := by
  obtain ⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sy,rf,fn,_,book,gl,_,vd,ed,prod,lift,dec,_,_,_⟩ := syntax_stock inc lev pool parδ
  obtain ⟨sats,bound,sm,ev⟩ := frozen_global_bank sy prod dec tower Par var glob
  obtain ⟨win,req,marks,worlds,reg⟩ := all_ranks inc lev o tower bt db sy rf fn pool book gl prod
    lift dec (sm.2 _ bt).2 (fun _ _ b _ => ev _ _ b)
  obtain ⟨largest,inside,inacc,stretch,tables⟩ :=
    registries_exist inc lev o tower bt db sy book parδ vd ed codes free (M.app sats (M.succ νL))
  exact ⟨⟨PP,X,f,enc,names,var,named,glob,codes,free,el,er,ml,mr,mt,fl,fr,bd,
    sats,bound,win,req,marks,largest,inside,inacc,stretch,inc,lev,o,tower,bt,db,
    sy,rf,fn,pool,book,gl,parδ,vd,ed,prod,lift,dec,sm,ev,worlds,reg,tables⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
