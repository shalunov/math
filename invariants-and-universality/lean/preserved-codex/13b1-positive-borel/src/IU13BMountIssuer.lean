import IU13BMountRestriction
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

theorem Decoder.agrees (d : Decoder M Y κ ρ E F l r)
    (z : AgreeOn M Y Z κ L) (kl : M.sub κ L) : Decoder M Z κ ρ E F l r := by
  have g {f} (a : M.mem f Y) (w : M.Map f κ κ) : M.mem f Z := by
    refine (z.square kl ?_).mp a
    intro p h
    obtain ⟨i,ik,rfl⟩ := w.1 _ h
    exact ⟨_,_,ik,(w.2 _ ik).1,rfl⟩
  exact ⟨g d.left d.fst,g d.right d.snd,d.fst,d.snd,d.full,d.cover⟩

structure IssuerChart (M : ZFCModel.{0}) (Y κ L ρ E F G V I B : M.obj) : Prop where
  terms : LowTerms M Y κ L ρ E V
  vy : M.mem V Y
  iy : M.mem I Y
  by' : M.mem B Y
  map : M.Map I V B
  onto : M.Onto I V B
  trans : M.isTrans B
  read : BinaryRecord M F I
  agrees : ∀ p, M.mem p V → M.app G p = M.app I p

theorem SourceTables.chart (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T R N G)
    (o : Local M Z) (bz : Bounds M Z) (k : M.mem κ Z) (b : M.mem L Z)
    (y : Local M Y) (byd : Bounds M Y) (ly : M.mem L Y) (tr : M.isTrans L)
    (z : AgreeOn M Y Z κ L) (kl : M.sub κ L) (jy : M.mem J Y)
    (bound : ∀ p, ShortRepresentative M κ L Z E ρ p → M.mem (M.app G p) J) :
    ∃ V I B, IssuerChart M Y κ L ρ E F G V I B := by
  obtain ⟨V,vy,w⟩ := y.bounded_chart byd t.crit ly t.supp t.unary kl
  have w' := agrees_chart w z
  have sub := low_sub c.terms w' (o.trans _ b)
  obtain ⟨μ,my,m⟩ := y.edges t.binary vy
  have stk := t.domains.stocks
  have rect := stk.rectangles o k y t.crit z kl t.boolean
  have dom := stk.domain o k z kl
  obtain ⟨_,_,_,cl⟩ := classes c.terms t.boolean rect dom (t.coordinates.agrees z kl) o bz k
  have ref := (c.identify cl).2
  have h := c.bounded o k b tr rect w' (fun p a => bound _ ((w' _).mp a)) m
  obtain ⟨I,B,iy,by',u,v,r,s⟩ := h.internal y byd my vy jy
  exact ⟨V,I,B,w,vy,iy,by',u,v,r,h.record m stk
    (fun _ _ a b => (ref _ _ (sub _ a) (sub _ b)).2.mp) u s,s⟩
end IU13B1.Neeman
