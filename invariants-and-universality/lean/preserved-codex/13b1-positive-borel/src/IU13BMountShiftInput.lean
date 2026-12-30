import IU13BMountStep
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

/-- The lower common cut is used on internal subsets, including codes
for two columns. It need not contain the external power set. -/
structure Transfer (M : ZFCModel.{0}) (Y X Z Q π σ κ ρ E F θ J L : M.obj) : Prop where
  fromSource : Local M Z
  fromIssuer : Local M Y
  toSource : Local M Q
  toIssuer : Local M X
  bz : Bounds M Z
  pred : Elementary M Z Q π
  issuer : Elementary M Y X σ
  cut : RegularCut M Y θ J L
  wt : M.mem M.omega θ
  common : M.sub L Z
  kl : M.mem κ L
  r : M.mem ρ Y
  first : M.mem E Y
  second : M.mem F Y
  fix : ∀ x, M.mem x L → M.app π x = M.app σ x

namespace Transfer
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
include d

theorem key (u : Entry M Z κ ρ E f a) :
    Entry M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app π f) (M.app σ a) := by
  obtain ⟨fz,ar,D,B,p,e,t⟩ := u
  have dy := key_mem d.fromIssuer.trans d.first e
  have dl := d.cut.downward dy d.kl p.1
  have dz := d.common _ dl
  obtain ⟨C,cz,fc,tr⟩ := d.bz _ fz
  have m : M.Map f D C := ⟨p.2.map.1,fun _ i =>
    ⟨edge_mem tr fc (p.2.map.2 _ i).2,(p.2.map.2 _ i).2⟩⟩
  have g := elementary_literal_map_image d.pred d.fromSource.trans d.toSource.trans dz cz fz m
  have sub : M.sub (M.app π D) (M.app σ κ) := by
    rw [←d.fix _ d.kl]
    have q : ∀ i, M.mem i Q → M.mem i (M.app π D) → M.mem i (M.app π κ) :=
      (d.pred.transfer3 (((member M 2 0).imp (member M 2 1)).all 2) dz (d.common _ d.kl) dz).mp
        (fun _ _ => p.1 _)
    exact fun _ i => q _ (d.toSource.trans _ (d.pred.1.2 _ dz).1 _ i) i
  have z := d.issuer.atPair d.fromIssuer.trans d.toIssuer.trans d.first e
  rw [←d.fix _ dl] at z
  exact ⟨(d.pred.1.2 _ fz).1,(d.issuer.mem_iff (d.fromIssuer.trans _ d.r _ ar) d.r).mpr ar,
    _,_,⟨sub,LevyGraph.of_map ⟨g.1,fun _ i =>
      ⟨d.toSource.trans _ (d.pred.1.2 _ cz).1 _ (g.2 _ i).1,(g.2 _ i).2⟩⟩⟩,z,
    (d.issuer.mem_iff (d.fromIssuer.trans _ d.r _ ar) (edge_mem d.fromIssuer.trans d.first e)).mpr t⟩

theorem square (s : M.mem S Y) (h : PairSet M κ S) : M.mem S L := by
  obtain ⟨I,il,t⟩ := (d.cut.relative_local d.fromIssuer d.wt).square d.kl
  exact d.cut.downward s il (fun _ e => (t _).mpr (h _ e))
end Transfer
end IU13B1.Neeman
