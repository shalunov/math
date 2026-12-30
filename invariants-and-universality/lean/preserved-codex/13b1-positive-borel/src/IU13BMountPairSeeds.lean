import IU13BMountReceipt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

variable {f b : M.obj}
namespace Plane
variable (m : Plane M Q κ Λ E F H T R P G)
include m

theorem function_seed (o : OrderProjection M κ Λ F H)
    (fq : M.mem f Q) (mf : M.Map f κ κ)
    (al : M.mem a Λ) (bl : M.mem b Λ) (c : M.atPair F f C) (edge : M.atPair C a b) :
    ev M G f a = b := by
  obtain ⟨d,dq,id',fixd⟩ := m.loc.choice (fun _ _ i y => y = i) (equal M 5 4)
    _ m.crit _ m.crit _ m.crit (fun i k => ⟨i,k,rfl⟩)
  have map {g} (v : M.Map g κ κ) : M.Map g κ Q :=
    ⟨v.1,fun _ k => ⟨m.loc.trans _ m.crit _ (v.2 _ k).1,(v.2 _ k).2⟩⟩
  have test : ShortBinaryTest M f d f true := by
    intro z
    constructor
    · intro zf
      obtain ⟨i,h,rfl⟩ := mf.1 _ zf
      have y := mf.2 _ h
      exact ⟨_,_,_,_,y.2,(id'.2 _ y.1).2,rfl,(fixd _ y.1).symm⟩
    rintro ⟨i,j,x,y,u,v,rfl,h⟩
    change x = y at h
    have e := (map_at id' v).symm.trans (fixd _ (pair_domain id' v).1)
    rw [←e,←h]
    exact u
  have t := (m.total fq (map mf) al).stock m.terms
  have u := (m.total dq (map id') bl).stock m.terms
  exact (show ev M G f a = ev M G d b from (m.eq _ _ t u).mpr
    ⟨_,_,_,_,_,_,rfl,rfl,test,c,edge⟩).trans (m.seed_value o dq id' fixd b bl)

theorem pair_seed (o : OrderProjection M κ Λ F H) (dec : Decoder M Q κ Λ E F l r)
    (al : M.mem a Λ) (bl : M.mem b Λ) :
    ∃ f c, Entry M Q κ Λ E f c ∧ ev M G f c = M.ordered a b ∧
      ∀ i, M.mem i κ → ∃ x y, M.mem x κ ∧ M.mem y κ ∧ M.app f i = M.ordered x y := by
  obtain ⟨c,A,B,cl,u,v,g,h⟩ := dec.cover _ _ al bl
  have map {f} (v : M.Map f κ κ) : M.Map f κ Q :=
    ⟨v.1,fun _ k => ⟨m.loc.trans _ m.crit _ (v.2 _ k).1,(v.2 _ k).2⟩⟩
  have x := map dec.fst
  have y := map dec.snd
  obtain ⟨s,sq,ms,sf⟩ := m.loc.pairs m.bounds m.crit dec.left dec.left x x
  obtain ⟨t,tq,mt,tf⟩ := m.loc.pairs m.bounds m.crit dec.left dec.right x y
  obtain ⟨w,wq,mw,wf⟩ := m.loc.pairs m.bounds m.crit sq tq ms mt
  have atRow i (hi : M.mem i κ) : M.app w i = M.ordered (M.app l i) (M.app r i) := by
    rw [wf _ hi,sf _ hi,tf _ hi]
    rfl
  refine ⟨w,c,m.total wq mw cl,?_,fun i k => ⟨_,_,(dec.fst.2 _ k).1,(dec.snd.2 _ k).1,atRow _ k⟩⟩
  rw [m.ordered (m.total dec.left x cl) (m.total dec.right y cl) m.crit (fun _ t => t)
    m.full cl x y wq mw atRow,m.function_seed o dec.left dec.fst cl al u g,
    m.function_seed o dec.right dec.snd cl bl v h]
end Plane
end IU13B1.Neeman
