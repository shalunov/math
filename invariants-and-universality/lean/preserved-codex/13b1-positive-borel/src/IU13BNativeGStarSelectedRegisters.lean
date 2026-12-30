import IU13BNativeRule5PacketWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def IITriple (M : ZFCModel.{0}) (l t u : M.obj) : M.obj :=
  M.ordered l (M.ordered t u)

theorem actual_ii_triple_decoders {D W C : M.obj}
    (stock : ∀ v, M.mem v D → ∃ l t u, v = IITriple M l t u ∧ M.mem t W ∧ M.mem u C) :
    ∃ Word Typ, M.Map Word D W ∧ M.Map Typ D C ∧
      ∀ l t u, M.mem (IITriple M l t u) D →
        M.app Word (IITriple M l t u) = t ∧ M.app Typ (IITriple M l t u) = u := by
  obtain ⟨Word,wr⟩ := M.relate D W (M.env D)
    (fun s => ∃ l u p, s 0 = M.ordered l p ∧ p = M.ordered (s 1) u) (by sets16410)
  obtain ⟨Typ,tr⟩ := M.relate D C (M.env D)
    (fun s => ∃ l t p, s 0 = M.ordered l p ∧ p = M.ordered t (s 1)) (by sets16410)
  change M.Rel D W Word (fun v t => ∃ l u p, v = M.ordered l p ∧ p = M.ordered t u) at wr
  change M.Rel D C Typ (fun v u => ∃ l t p, v = M.ordered l p ∧ p = M.ordered t u) at tr
  have wm : M.Map Word D W := (wr.map (by
    intro v hv
    obtain ⟨l,t,u,rfl,tw,_⟩ := stock _ hv
    refine ⟨t,tw,⟨l,u,_,rfl,rfl⟩,?_⟩
    rintro t' _ ⟨l',u',_,e,rfl⟩
    exact (ordered_inj (M := M) (ordered_inj (M := M) e).2).1.symm)).1
  have cm : M.Map Typ D C := (tr.map (by
    intro v hv
    obtain ⟨l,t,u,rfl,_,uc⟩ := stock _ hv
    refine ⟨u,uc,⟨l,t,_,rfl,rfl⟩,?_⟩
    rintro u' _ ⟨l',t',_,e,rfl⟩
    exact (ordered_inj (M := M) (ordered_inj (M := M) e).2).2.symm)).1
  refine ⟨Word,Typ,wm,cm,?_⟩
  intro l t u hv
  obtain ⟨l',t',u',e,tw,uc⟩ := stock _ hv
  obtain ⟨tl,ul⟩ := ordered_inj (M := M) (ordered_inj (M := M) e).2
  exact ⟨map_at wm ((wr.2 _ _ hv (tl.symm ▸ tw)).mpr ⟨l,u,_,rfl,rfl⟩),
    map_at cm ((tr.2 _ _ hv (ul.symm ▸ uc)).mpr ⟨l,t,_,rfl,rfl⟩)⟩

theorem actual_selected_round_registers {A D W C F sel full : M.obj}
    (fm : M.Map F M.omega D) (sm : M.Map sel M.omega M.omega)
    (am : M.Map full M.omega A)
    (moves : ∀ v, M.mem v D → ∃ l t u, v = IITriple M l t u ∧ M.mem t W ∧ M.mem u C)
    (records : ∀ a, M.mem a A → ∃ r : GStarRound M,
      a = packet r ∧ M.mem r.t W ∧ M.mem r.u C)
    (selected : ∀ n, M.mem n M.omega → ∀ r : GStarRound M,
      M.app full n = packet r → M.app F (M.app sel n) = IITriple M r.l r.t r.u) :
    ∃ Word Typ Y U, M.Map Word D W ∧ M.Map Typ D C ∧
      M.Map Y M.omega W ∧ M.Map U M.omega C ∧
      (∀ n, M.mem n M.omega →
        M.app Y n = M.app Word (M.app F (M.app sel n)) ∧
        M.app U n = M.app Typ (M.app F (M.app sel n))) ∧
      ∀ n, M.mem n M.omega → ∀ r : GStarRound M, M.app full n = packet r →
        M.app Y n = r.t ∧ M.app U n = r.u := by
  obtain ⟨Word,Typ,wm,cm,decode⟩ := actual_ii_triple_decoders moves
  obtain ⟨WT,wr,wmap⟩ := round_reader .target A W (fun a ha => by
    obtain ⟨r,eq,tw,_⟩ := records _ ha
    exact ⟨r,eq,tw⟩)
  obtain ⟨UT,ur,umap⟩ := round_reader .inputType A C (fun a ha => by
    obtain ⟨r,eq,_,uc⟩ := records _ ha
    exact ⟨r,eq,uc⟩)
  obtain ⟨Y,ym,Yread⟩ := gstar_history_track am wmap
  obtain ⟨U,um,Uread⟩ := gstar_history_track am umap
  have track (n) (nw : M.mem n M.omega) (r : GStarRound M) (p : M.app full n = packet r) :
      M.app Y n = r.t ∧ M.app U n = r.u := by
    have hp : M.mem (packet r) A := p ▸ (am.2 _ nw).1
    rw [Yread _ nw,Uread _ nw,p]
    exact ⟨round_reader_exact wr wmap hp,round_reader_exact ur umap hp⟩
  refine ⟨Word,Typ,Y,U,wm,cm,ym,um,?_,track⟩
  intro n nw
  obtain ⟨r,p,_,_⟩ := records _ (am.2 _ nw).1
  have pick := selected _ nw _ p
  have hd := (fm.2 _ (sm.2 _ nw).1).1
  rw [pick] at hd ⊢
  obtain ⟨a,b⟩ := decode _ _ _ hd
  obtain ⟨y,u⟩ := track _ nw _ p
  exact ⟨y.trans a.symm,u.trans b.symm⟩

end IU13B1.NativeGstar
