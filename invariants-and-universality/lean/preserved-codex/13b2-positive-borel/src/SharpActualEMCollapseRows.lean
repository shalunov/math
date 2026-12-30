import SharpActualEMLiteralRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {H U T F A S S' E D I R W E' D' I' R' W' : V.obj}

/-- The same graph relates all internal slots, including nonstandard ones. -/
def sharpEMRelated (V : ZFCModel.{0}) (F g t : V.obj) : Prop :=
  ∀ i x y, V.atPair g i x → V.atPair t i y → V.atPair F x y

theorem sharp_em_map_widen {g X Y : V.obj} (gm : V.Map g V.omega X) (sub : V.sub X Y) :
    V.Map g V.omega Y :=
  ⟨gm.1,fun i iw => ⟨sub _ (gm.2 i iw).1,(gm.2 i iw).2⟩⟩

theorem sharp_actual_em_related_push {g t b u x y : V.obj}
    (gm : V.Map g V.omega H) (tm : V.Map t V.omega T)
    (bm : V.Map b V.omega H) (um : V.Map u V.omega T)
    (old : sharpEMRelated V F g t) (xy : V.atPair F x y)
    (gb : sharpAssignmentPush V g b x) (tu : sharpAssignmentPush V t u y) :
    sharpEMRelated V F b u := by
  intro i z w iz iw
  rcases V.pred i (pair_domain bm iz).1 with rfl|⟨j,jw,rfl⟩
  · have e := (map_at bm gb.1).symm.trans (map_at bm iz)
    have d := (map_at um tu.1).symm.trans (map_at um iw)
    exact e ▸ d ▸ xy
  · have gj := (gm.2 _ jw).2
    have tj := (tm.2 _ jw).2
    have e := (map_at bm (gb.2 _ _ _ jw rfl gj)).symm.trans (map_at bm iz)
    have d := (map_at um (tu.2 _ _ _ jw rfl tj)).symm.trans (map_at um iw)
    exact e ▸ d ▸ old _ _ _ gj tj

theorem sharp_actual_em_collapse_atoms {g t c : V.obj} (G : SharpEMDecoder V)
    (fm : V.Map F H T) (fi : V.InjOn F H)
    (mem : ∀ x y, V.mem x H → V.mem y H → (V.mem (V.app F x) (V.app F y) ↔ V.mem x y))
    (mark : ∀ x, V.mem x H → (V.mem (V.app F x) A ↔ V.mem x A))
    (gm : V.Map g V.omega H) (tm : V.Map t V.omega T) (rel : sharpEMRelated V F g t) :
    sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A c g ↔
      sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A c t := by
  have read (i x : V.obj) (e : V.atPair g i x) : V.atPair t i (V.app F x) := by
    have a := (tm.2 _ (pair_domain gm e).1).2
    rw [map_at fm (rel _ _ _ e a)]
    exact a
  have lift (i y : V.obj) (e : V.atPair t i y) :
      ∃ x, V.mem x H ∧ V.atPair g i x ∧ V.app F x = y := by
    obtain ⟨xh,xg⟩ := gm.2 _ (pair_domain tm e).1
    exact ⟨_,xh,xg,map_at fm (rel _ _ _ xg e)⟩
  constructor
  · rintro (⟨i,j,x,ci,cj,ix,jx⟩|⟨i,j,x,y,ci,cj,ix,jy,xy⟩|⟨i,x,ci,ix,xa⟩)
    · exact .inl ⟨i,j,_,ci,cj,read _ _ ix,read _ _ jx⟩
    · exact .inr (.inl ⟨i,j,_,_,ci,cj,read _ _ ix,read _ _ jy,
        (mem _ _ (pair_domain gm ix).2 (pair_domain gm jy).2).mpr xy⟩)
    · exact .inr (.inr ⟨i,_,ci,read _ _ ix,(mark _ (pair_domain gm ix).2).mpr xa⟩)
  · rintro (⟨i,j,x,ci,cj,ix,jx⟩|⟨i,j,x,y,ci,cj,ix,jy,xy⟩|⟨i,x,ci,ix,xa⟩)
    · obtain ⟨a,ah,ia,ax⟩ := lift _ _ ix
      obtain ⟨b,bh,jb,bx⟩ := lift _ _ jx
      exact .inl ⟨i,j,a,ci,cj,ia,fi _ _ bh ah (bx.trans ax.symm) ▸ jb⟩
    · obtain ⟨a,ah,ia,rfl⟩ := lift _ _ ix
      obtain ⟨b,bh,jb,rfl⟩ := lift _ _ jy
      exact .inr (.inl ⟨i,j,a,b,ci,cj,ia,jb,(mem _ _ ah bh).mp xy⟩)
    · obtain ⟨a,ah,ia,rfl⟩ := lift _ _ ix
      exact .inr (.inr ⟨i,a,ci,ia,(mark _ ah).mp xa⟩)

def sharpEMReflectFalse (G : SharpEMDecoder V) (H U S : V.obj) : Prop :=
  ∀ c g, V.mem c G.C → V.Map g V.omega H →
    (∃ x, V.mem x U ∧ ¬ sharpEMInst V U S c g x) →
    ∃ x, V.mem x H ∧ ¬ sharpEMInst V U S c g x

/-- Compare literal rows by Foundation in V on disagreement ranks.
The same set A is used on both sides. -/
theorem sharp_actual_em_all_code_collapse
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G T A E' D' I' S' R' W')
    (hu : V.sub H U) (fm : V.Map F H T) (fi : V.InjOn F H) (fo : V.Onto F H T)
    (mem : ∀ x y, V.mem x H → V.mem y H → (V.mem (V.app F x) (V.app F y) ↔ V.mem x y))
    (mark : ∀ x, V.mem x H → (V.mem (V.app F x) A ↔ V.mem x A))
    (closed : sharpEMReflectFalse G H U S) :
    ∀ c g t, V.mem c G.C → V.Map g V.omega H → V.Map t V.omega T →
      sharpEMRelated V F g t → (V.atPair S c g ↔ V.atPair S' c t) := by
  let w := push G.K (push V.omega (push H (push T (push F (push S (V.env S'))))))
  obtain ⟨B,bad⟩ := V.cut V.omega w (fun s => ∃ c g t,
    V.atPair (s 1) c (s 0) ∧ V.Map g (s 2) (s 3) ∧ V.Map t (s 2) (s 4) ∧
    sharpEMRelated V (s 5) g t ∧ ¬ (V.atPair (s 6) c g ↔ V.atPair (s 7) c t))
    (by unfold sharpEMRelated; sets16410)
  change ∀ i, V.mem i B ↔ V.mem i V.omega ∧ ∃ c g t, V.atPair G.K c i ∧
    V.Map g V.omega H ∧ V.Map t V.omega T ∧ sharpEMRelated V F g t ∧
      ¬ (V.atPair S c g ↔ V.atPair S' c t) at bad
  intro c₀ g₀ t₀ c₀c g₀m t₀m rel₀
  apply Classical.byContradiction
  intro diff₀
  have k₀ := G.rank.2 c₀ c₀c
  have b₀ := (bad _).mpr ⟨k₀.1,c₀,g₀,t₀,k₀.2,g₀m,t₀m,rel₀,diff₀⟩
  obtain ⟨i,ib,min⟩ := V.laws.foundation B (nonempty_set b₀)
  obtain ⟨_,c,g,t,ci,gm,tm,rel,diff⟩ := (bad _).mp ib
  have cc := (pair_domain G.rank ci).1
  have gu := sharp_em_map_widen gm hu
  have near (d b u : V.obj) (dc : V.mem d G.C)
      (edge : V.atPair G.Fl c d ∨ V.atPair G.Fr c d ∨ V.atPair G.Bdy c d)
      (bm : V.Map b V.omega H) (um : V.Map u V.omega T) (rel' : sharpEMRelated V F b u) :
      V.atPair S d b ↔ V.atPair S' d u := by
    apply Classical.byContradiction
    intro disagree
    have di := G.decrease _ _ cc dc edge
    rw [map_at G.rank ci] at di
    have k := G.rank.2 d dc
    exact min _ di ((bad _).mpr ⟨k.1,d,b,u,k.2,bm,um,rel',disagree⟩)
  have inst (d x : V.obj) (dc : V.mem d G.C) (cd : V.atPair G.Bdy c d) (xh : V.mem x H) :
      sharpEMInst V U S d g x ↔ sharpEMInst V T S' d t (V.app F x) := by
    obtain ⟨b,bm,gb⟩ := sharp_assignment_push_exists xh gm
    obtain ⟨u,um,tu⟩ := sharp_assignment_push_exists (fm.2 _ xh).1 tm
    have bu := sharp_em_map_widen bm hu
    have row := near d b u dc (.inr (.inr cd)) bm um
      (sharp_actual_em_related_push gm tm bm um rel (fm.2 _ xh).2 gb tu)
    constructor
    · rintro ⟨b',bm',gb',yes⟩
      exact ⟨u,um,tu,row.mp (sharp_assignment_push_unique gu bm' bu gb' gb ▸ yes)⟩
    · rintro ⟨u',um',tu',yes⟩
      exact ⟨b,bu,gb,row.mpr (sharp_assignment_push_unique tm um' um tu' tu ▸ yes)⟩
  apply diff
  rw [old.step c g cc gu,new.step c t cc tm]
  apply or_congr (sharp_actual_em_collapse_atoms G fm fi mem mark gm tm rel)
  apply or_congr
  · constructor
    · rintro ⟨d,e,dc,ec,l,r,k⟩
      exact ⟨d,e,dc,ec,l,r,(imp_congr (near d g t dc (.inl l) gm tm rel)
        (near e g t ec (.inr (.inl r)) gm tm rel)).mp k⟩
    · rintro ⟨d,e,dc,ec,l,r,k⟩
      exact ⟨d,e,dc,ec,l,r,(imp_congr (near d g t dc (.inl l) gm tm rel)
        (near e g t ec (.inr (.inl r)) gm tm rel)).mpr k⟩
  · apply and_congr Iff.rfl
    constructor
    · intro h d y dc cd yt
      obtain ⟨x,xh,rfl⟩ := fo _ yt
      exact (inst d x dc cd xh).mp (h d x dc cd (hu _ xh))
    · intro h d x dc cd xu
      apply Classical.byContradiction
      intro no
      obtain ⟨z,zh,bad⟩ := closed d g dc gm ⟨x,xu,no⟩
      exact bad ((inst d z dc cd zh).mpr (h d _ dc cd (fm.2 _ zh).1))

end IU13B2.Dyadic.InternalTree.Loom
