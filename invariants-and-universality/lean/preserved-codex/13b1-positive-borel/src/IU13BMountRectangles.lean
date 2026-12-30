import IU13BMountStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {κ Λ Q L : M.obj}

theorem TwoStocks.rectangles (t : TwoStocks M X κ Λ E F) (q : Local M Q) (k : M.mem κ Q)
    (x : Local M X) (kx : M.mem κ X) (z : AgreeOn M X Q κ L) (kl : M.sub κ L)
    (c : Cube M κ Λ E F H) : Rectangles M Q κ E F := by
  obtain ⟨W,Z,m,_,h⟩ := t.binary
  have bd {S C i j} (e : M.atPair F S C) (p : M.atPair C i j) :=
    (h _ (pair_domain m e).2).args p
  constructor
  · exact fun _ _ _ a b => (map_at m a).symm.trans (map_at m b)
  · intro d dq s
    obtain ⟨U,V,e,r⟩ := t.unary
    exact ⟨_,(e.2 _ ((r _).mpr ⟨z.unary kl q x kx dq s,s⟩)).2⟩
  · intro f g S u v b I p sub
    exact t.hit q k z kl u v b (fun _ a => (p _).mp (sub _ a))
  · intro d A S C a s src i j hit
    obtain ⟨u,v⟩ := bd s hit
    have w := triple_in u v u
    have p := c.sign w (c.unary _ _ a 0)
    have r := c.sign w (c.binary _ _ s 0 1)
    obtain ⟨y,_,l,b⟩ := c.realize (c.meet w p r) w
    exact l.mpr (src _ _ (b.mp hit))
  intro d A S C T B a s e src i j
  have inside (u : M.mem i Λ) (v : M.mem j Λ) :
      M.atPair B i j ↔ M.atPair C i j ∧ M.mem j A := by
    have w := triple_in u v u
    have p := c.sign w (c.unary _ _ a 1)
    have r := c.sign w (c.binary _ _ s 0 1)
    have g := c.sign w (c.binary _ _ e 0 1)
    obtain ⟨y,_,b,l,h⟩ := c.realize (c.meet w g (c.meet w r p)) w
    exact b.trans ((src (y 0) (y 1)).trans (and_congr l.symm h.symm))
  exact ⟨fun p => (inside (bd e p).1 (bd e p).2).mp p,
    fun p => (inside (bd s p.1).1 (bd s p.1).2).mpr p⟩
end IU13B1.Neeman
