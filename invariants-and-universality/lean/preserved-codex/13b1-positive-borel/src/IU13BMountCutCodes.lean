import IU13BMountPairTransfer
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

/-- Every internally coded relation on the cut's ordinal parameter
is in the cut. The two domain stocks need only agree on small sets. -/
theorem RegularCut.codes_from (r : RegularCut M X α H L) (h : Local M X)
    (w : M.mem M.omega α) (k : M.mem κ L) (z : AgreeOn M X Q κ L)
    (s : M.mem S Q) (u : PairSet M κ S) : M.mem S L := by
  have l := r.relative_local h w
  obtain ⟨I,i,p⟩ := l.square k
  have xs := (z.square (l.trans _ k) u).mpr s
  exact r.downward xs i (fun x m => (p _).mpr (u x m))

theorem Lifted.plane (m : Lifted M Q σ κ ρ E F H l r T R P G)
    (q : Stocked M Q) (kq : M.mem (M.app σ κ) Q) :
    Plane M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H) T R P G :=
  ⟨m.toCarrier,m.boolean,m.rect,m.domain,q.toLocal,q.bounds,kq,m.codes.full,
     fun _ _ a b => (m.exactRead _ _ a b).1,fun _ _ a b => (m.exactRead _ _ a b).2⟩

theorem Lifted.return_code (m : Lifted M Q σ κ ρ E F H l r T R P G)
    (q : Stocked M Q) (x : Stocked M X)
    (issuer : Elementary M Y X σ) (ty : M.isTrans Y) (wr : M.mem M.omega ρ)
    (t : SourceTables M Y κ ρ E F H K l r)
    (w : IssuerChart M Y κ L ρ E F G₀ V I B)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (cut : RegularCut M Y α U L) (wa : M.mem M.omega α) (sy : M.mem (M.succ α) Y)
    (kl : M.mem κ L) (lq : M.mem (M.app σ L) Q)
    (sp : M.mem S P) (s : PairSet M (M.app σ ρ) S) : M.mem S X := by
  have y := x.toLocal.down issuer ty (ty _ t.supp _ wr)
  obtain ⟨cut',w'⟩ := regular_image cut wa issuer x.trans sy
  have kk := (issuer.mem_iff t.crit cut.inner).mpr kl
  have kq := q.trans _ lq _ kk
  obtain ⟨u,h,e⟩ := (m.plane q kq).low_pairs m.normal m.codes
    (fun _ v c => cut'.codes_from x.toLocal w' kk same v c) sp s
  have ch := agrees_chart
    (image_chart issuer y.toFiniteCore x.trans t.crit cut.inner t.supp t.unary w.vy w.terms) same
  have tr := cut'.hist.transitive (at_top _ _) cut'.top
  obtain ⟨win,_⟩ := copied_window m.toCarrier m.rect q.toLocal kq lq tr ch issuer y.toFiniteCore x.trans
    w.vy w.by' t.binary w.iy w.map w.onto w.trans w.read
  have v := (ch _).mpr h
  have eq := (m.toCarrier.compare win u v).symm.trans e
  exact eq ▸ x.trans _ (issuer.1.2 _ w.by').1 _ (win.map.2 _ v).1
end IU13B1.Neeman
