import IU13BMountApprox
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

theorem Local.merge (h : Local M Y) (b : Bounds M Y) (my : M.mem μ Y)
    (vy : M.mem V Y) (jy : M.mem J Y) :
    ∃ I, M.mem I Y ∧ M.Rel V J I (Seen M Y μ) := by
  obtain ⟨D,dy,c,t⟩ := b _ (h.pair vy jy)
  have l := t _ c V ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have r := t _ c J ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨W,wy,v⟩ := h.square dy
  have dy' := h.ordered vy jy
  have py := h.ordered my dy'
  obtain ⟨I,iy,q⟩ := h.sep wy py (TraceRow M) (trace_row_adm M)
  have read z (zi : M.mem z I) :
      ∃ x y, M.mem x V ∧ M.mem y J ∧ z = M.ordered x y ∧ Seen M Y μ x y := by
    obtain ⟨zw,_,a,_,d,u,_,f,_,m,o,x,xx,y,yy,g,xv,yj,T,ty,k,p⟩ := (q _).mp zi
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans py a d).mp u)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans d f m).mp o)
    exact ⟨_,_,xv,yj,(ordered_in_iff h.trans (h.trans _ wy _ zw) xx yy).mp g,
      T,ty,(approx_iff h.trans a ty).mp k,(graphIn_iff h.trans ty xx yy).mp p⟩
  refine ⟨I,iy,fun _ z => ?_,fun x y xv yj => ?_⟩
  · obtain ⟨x,y,a,b,c,_⟩ := read _ z
    exact ⟨x,y,a,b,c⟩
  constructor
  · intro e
    obtain ⟨_,_,_,_,o,g⟩ := read _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) o
    exact g
  rintro ⟨T,ty,f,g⟩
  have xx := h.trans _ vy _ xv
  have yy := h.trans _ jy _ yj
  exact (q _).mpr ⟨(v _).mpr ⟨_,_,t _ l _ xv,t _ r _ yj,rfl⟩,
    _,my,_,dy',(ordered_in_iff h.trans py my dy').mpr rfl,
    _,vy,_,jy,(ordered_in_iff h.trans dy' vy jy).mpr rfl,
    _,xx,_,yy,(ordered_in_iff h.trans (h.ordered xx yy) xx yy).mpr rfl,xv,yj,
    T,ty,(approx_iff h.trans my ty).mpr f,(graphIn_iff h.trans ty xx yy).mpr g⟩

structure BoundedRead (M : ZFCModel.{0}) (V μ G J : M.obj) : Prop where
  wf : InternallyWellFounded M V μ
  dom : ∀ x z, M.atPair μ z x → M.mem z V
  total : ∀ x, M.mem x V → M.atPair G x (M.app G x) ∧ M.mem (M.app G x) J
  unique : ∀ x y, M.atPair G x y → M.app G x = y
  law : ∀ x, M.mem x V → ∀ y,
    M.mem y (M.app G x) ↔ ∃ z, M.atPair μ z x ∧ M.app G z = y

theorem BoundedRead.sound (h : BoundedRead M V μ G J) (a : Approx M μ I)
    (xv : M.mem x V) (e : M.atPair I x y) : M.app G x = y := by
  by_contra no
  obtain ⟨D,d⟩ := M.cut V (push I (M.env G))
    (fun s => ∃ y t, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) t ∧ t ≠ y) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x V ∧ ∃ y t, M.atPair I x y ∧ M.atPair G x t ∧ t ≠ y at d
  obtain ⟨p,pd,l⟩ := h.wf D (fun _ w => ((d _).mp w).1)
    ⟨x,(d _).mpr ⟨xv,y,_,e,(h.total _ xv).1,no⟩⟩
  obtain ⟨pv,r,t,pr,pt,n⟩ := (d _).mp pd
  have eq z b (zp : M.atPair μ z p) (zb : M.atPair I z b) : M.app G z = b := by
    have v := h.dom _ _ zp
    by_contra q
    exact l z ((d _).mpr ⟨v,b,_,zb,(h.total _ v).1,q⟩) zp
  apply n
  rw [←h.unique p t pt]
  apply M.laws.ext
  intro b
  rw [h.law _ pv]
  constructor
  · rintro ⟨z,zp,rfl⟩
    obtain ⟨u,zu,ur⟩ := (a _ _ pr).1 _ zp
    exact (eq _ _ zp zu).symm ▸ ur
  intro br
  obtain ⟨z,zp,zb⟩ := (a _ _ pr).2 _ br
  exact ⟨_,zp,eq _ _ zp zb⟩
end IU13B1.Neeman
