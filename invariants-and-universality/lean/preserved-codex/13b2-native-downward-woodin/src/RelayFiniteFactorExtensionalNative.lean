import RelaySeedSeparationNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

def FiniteFactorValue (V : ZFCModel.{0}) (j G ell A u : V.obj) :=
  ∃ n z f, V.mem n V.omega ∧ V.Map z n ell ∧
    V.Map f (V.app G n) A ∧ V.atPair (V.app j f) z u

/-- The actual finite-support factor image is extensional under its
inherited membership. Two arbitrary representations are first mounted
on one internally constructed common seed, then separated by an
evaluated genuine source choice function at that very same seed. -/
theorem finite_factor_extensional
    {V : ZFCModel.{0}} {δ W X Y j κ Base ell C I F G A U a₀ : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (inc : V.sub (V.app W δ) X)
    (κδ : V.mem κ δ) (ωκ : V.mem V.omega κ) (baseX : V.mem Base X)
    (fix : ∀ u, V.mem u κ → V.app j u = u)
    (stock : SeedTable V X Y j C I F)
    (covers : ∀ L, V.mem L C → V.mem (V.power L) X)
    (gm : V.Map G V.omega (V.app W δ))
    (roster : ∀ n, V.mem n V.omega → SupportStock V n Base (V.app G n))
    (range : ∀ n, V.mem n V.omega → V.mem (V.app G n) C)
    (allSeeds : ∀ n z, V.mem n V.omega → V.Map z n ell → V.mem z (V.app j (V.app G n)))
    (aX : V.mem A X) (transA : V.isTrans A) (nonA : V.mem a₀ A)
    (bound : ∀ n, V.mem n V.omega → ∀ f, V.Map f (V.app G n) A → V.mem f X)
    (factor : ∀ u, V.mem u U ↔ FiniteFactorValue V j G ell A u) :
    ∀ u v, V.mem u U → V.mem v U → u ≠ v → ∃ w, V.mem w U ∧ Separates V w u v := by
  intro u v uu vv neq
  obtain ⟨n,z,f,nn,zn,fm,zu⟩ := (factor _).mp uu
  obtain ⟨m,t,g,mn,tm,gm',tv⟩ := (factor _).mp vv
  obtain ⟨k,r,p,q,kk,rm,pm,qm,oldZ,oldT⟩ := internal_finite_seed_amalgam nn mn zn tm
  have ri := allSeeds _ _ kk rm
  obtain ⟨a,_,ax,am,au,_,_,_⟩ := resample_same_extender_factor i h e tx ty inc κδ ωκ baseX fix
    stock covers (range _ kk) (range _ nn) (gm.2 _ kk).1 (gm.2 _ nn).1
    (roster _ kk) (roster _ nn) nn kk pm rm zn oldZ ri (bound _ nn _ fm) fm aX
    (bound _ kk) zu
  obtain ⟨b,_,bx,bm,bv,_,_,_⟩ := resample_same_extender_factor i h e tx ty inc κδ ωκ baseX fix
    stock covers (range _ kk) (range _ mn) (gm.2 _ kk).1 (gm.2 _ mn).1
    (roster _ kk) (roster _ mn) mn kk qm rm tm oldT ri (bound _ mn _ gm') gm' aX
    (bound _ kk) tv
  have dX := inc _ (gm.2 _ kk).1
  obtain ⟨s,w,_,sw,_,ww,separate⟩ :=
    separate_seed_values e tx ty dX aX ax bx am bm transA nonA (bound _ kk) ri au bv neq
  exact ⟨w,(factor _).mpr ⟨k,r,s,kk,rm,sw,ww⟩,separate⟩

end IU13B2.Dyadic.InternalTree.Loom
