import IU13BMountCofinalTransfer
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

/-- The representative domain maps onto every label, including labels
outside the pointwise image after applying elementarity. -/
theorem LowTerms.support (w : LowTerms M Y κ L ρ E V)
    (y : Local M Y) (k : M.mem κ Y) (s : M.sub κ L) (vy : M.mem V Y)
    (ry : M.mem ρ Y) (full : M.atPair E κ ρ) :
    ∃ f, M.mem f Y ∧ M.Map f V ρ ∧ M.Onto f V ρ := by
  have a : AdmittedTest M (fun X _ i z => ∃ u, M.mem u X ∧ OrderedIn M X i u z) :=
    (ordered_test M 4 0 5 (by decide) (by decide) (by decide)).some 0
  obtain ⟨f,fy,m,p⟩ := y.choice _ a _ vy _ ry _ k (by
    intro i hi
    obtain ⟨g,b,_,_,gy,br,_,_,_,rfl⟩ := (w _).mp hi
    exact ⟨_,br,_,gy,(ordered_in_iff y.trans (y.trans _ vy _ hi) gy (y.trans _ ry _ br)).mpr rfl⟩)
  obtain ⟨d,dy,md,_⟩ := y.identity k
  have ml : M.Map d κ L := ⟨md.1,fun _ h => ⟨s _ (md.2 _ h).1,(md.2 _ h).2⟩⟩
  refine ⟨_,fy,m,?_⟩
  intro b br
  have u := (w (M.ordered d b)).mpr
    ⟨d,b,κ,ρ,dy,br,⟨fun _ v => v,LevyGraph.of_map ml⟩,full,br,rfl⟩
  obtain ⟨i,iy,t⟩ := p _ u
  have eq := (ordered_in_iff y.trans (y.trans _ vy _ u) iy (y.trans _ ry _ (m.2 _ u).1)).mp t
  exact ⟨_,u,(ordered_inj (M := M) eq).2.symm⟩

theorem LowTerms.shifted_small (w : LowTerms M Y κ L ρ E V)
    (y : Local M Y) (k : M.mem κ Y) (s : M.sub κ L) (vy : M.mem V Y)
    (ry : M.mem ρ Y) (full : M.atPair E κ ρ)
    (small : NoCofinalMap M Y V α) (ay : M.mem α Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X) :
    NoCofinalMap M X (M.app σ ρ) (M.app σ α) := by
  obtain ⟨f,fy,m,o⟩ := w.support y k s vy ry full
  exact (small.quotient y vy ry ay fy m o).image e y.trans tx ry ay
end IU13B1.Neeman
