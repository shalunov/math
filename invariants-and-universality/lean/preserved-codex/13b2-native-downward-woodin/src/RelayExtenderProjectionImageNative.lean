import RelayExtenderIndexProjectionNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

private def ProjectionRead (V : ZFCModel.{0}) (X p P : V.obj) :=
  ∀ f, V.mem f X → ∀ q, V.mem q X → ∀ x, V.mem x X → ∀ y, V.mem y X →
    ∀ z, V.mem z X →
      graphIn V X P f q → graphIn V X p x y → graphIn V X f y z →
      graphIn V X q x z

private theorem projectionRead_adm (V : ZFCModel.{0}) :
    Adm V (fun X v => ProjectionRead V X (v 0) (v 1)) := by
  have a := graphIn_adm V 1 2 3 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 0 4 5 (by decide) (by decide) (by decide)
  have c := graphIn_adm V 2 5 6 (by decide) (by decide) (by decide)
  have d := graphIn_adm V 3 4 6 (by decide) (by decide) (by decide)
  refine ((a.imp (b.imp (c.imp d))).all 6 |>.all 5 |>.all 4 |>.all 3 |>.all 2).congr ?_
  intro X s
  simp (disch := decide) only [ProjectionRead,Function.update_self,Function.update_of_ne]

/-- The entire source projection graph, not just its values at pointwise
image seeds, applies correctly at every seed in the image support. -/
theorem elementary_projection_seed_read
    {V : ZFCModel.{0}} {X Y j D E p P : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (px : V.mem p X) (PX : V.mem P X) (pmap : V.Map P D E)
    (pg : ∀ f, V.mem f D → ComposedGraph V p f (V.app P f))
    {f q x y z : V.obj} (fY : V.mem f Y) (qY : V.mem q Y)
    (xY : V.mem x Y) (yY : V.mem y Y) (zY : V.mem z Y)
    (gam : V.atPair (V.app j P) f q) (xy : V.atPair (V.app j p) x y)
    (yz : V.atPair f y z) :
    V.atPair q x z := by
  have src : ProjectionRead V X p P := by
    intro f fX q qX x xX y yX z zX Pq px' fz
    have uq := (graphIn_iff tx PX fX qX).mp Pq
    have fd := (pair_domain pmap uq).1
    have qeq := map_at pmap uq
    have comp := pg f fd
    have h := (comp _ _).mpr ⟨y,(graphIn_iff tx px xX yX).mp px',
      (graphIn_iff tx fX yX zX).mp fz⟩
    exact (graphIn_iff tx qX xX zX).mpr (qeq.symm ▸ h)
  have img := (e.transfer3 (projectionRead_adm V) px PX px).mp src
  exact (graphIn_iff ty qY xY zY).mp
    (img _ fY _ qY _ xY _ yY _ zY
      ((graphIn_iff ty (e.1.2 _ PX).1 fY qY).mpr gam)
      ((graphIn_iff ty (e.1.2 _ px).1 xY yY).mpr xy)
      ((graphIn_iff ty fY yY zY).mpr yz))

/-- Coordinate selection on an actual target seed is the ordinary
internal composition by the same small index map (which is fixed),
regardless of whether the seed is in the pointwise image. -/
theorem elementary_projection_seed_exact
    {V : ZFCModel.{0}} {X Y j D E p P n m κ ell qA z q : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (px : V.mem p X) (PX : V.mem P X) (pmap : V.Map P D E)
    (pg : ∀ f, V.mem f D → ComposedGraph V p f (V.app P f))
    (nX : V.mem n X) (mX : V.mem m X) (nk : V.mem n κ) (mk : V.mem m κ)
    (ko : V.Ordinal κ) (fix : ∀ u, V.mem u κ → V.app j u = u)
    (pm : V.Map p n m) (zm : V.Map z m ell) (qn : V.Map q n qA)
    (zY : V.mem z Y) (qY : V.mem q Y) (gq : V.atPair (V.app j P) z q) :
    ∀ x, V.mem x n → V.app q x = V.app z (V.app p x) := by
  have index := elementary_fixes_support_indices e tx ty nX mX px nk mk ko fix pm
  have nY := (fix _ nk) ▸ (e.1.2 _ nX).1
  have mY := (fix _ mk) ▸ (e.1.2 _ mX).1
  intro x xn
  have pq := pm.2 _ xn
  have zp := zm.2 _ pq.1
  have xY := ty _ nY _ xn
  have yY := ty _ mY _ pq.1
  have zValueY : V.mem (V.app z (V.app p x)) Y := by
    have v := ty _ zY _ zp.2
    have r := ty _ v _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact ty _ r _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have zz := elementary_projection_seed_read e tx ty px PX pmap pg zY qY xY yY zValueY
    gq (index.symm ▸ pq.2) zp.2
  exact map_at qn zz

end IU13B2.Dyadic.InternalTree.Loom
