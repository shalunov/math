import IU13BMountCurrentCofinal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree

theorem same_value {D' : M.obj} (m : M.Map t k D') (m' : M.Map t' k' D')
    (comp : M.sub t t' ∨ M.sub t' t) (a : M.atPair t i x) (b : M.atPair t' i y) :
    x = y := by
  rcases comp with v|v
  · exact (map_at m' (v _ a)).symm.trans (map_at m' b)
  exact (map_at m a).symm.trans (map_at m (v _ b))

theorem Chain.unions (x : Chain M X p Γ Z) :
    ∃ b f, M.Map b M.omega M.omega ∧ M.Map f M.omega Γ ∧
      ∀ s t u, At M X s t u → M.sub t b ∧ M.sub u f := by
  obtain ⟨L,le⟩ := M.relate M.omega M.omega (M.env X)
    (fun q => ∃ s t u, Writes M (q 2) s t u ∧ M.atPair t (q 0) (q 1))
    (by unfold Writes; sets16410)
  obtain ⟨R,re⟩ := M.relate M.omega Γ (M.env X)
    (fun q => ∃ s t u, Writes M (q 2) s t u ∧ M.atPair u (q 0) (q 1))
    (by unfold Writes; sets16410)
  obtain ⟨b,bm,readb⟩ := select le fun n nw => by
    obtain ⟨s,t,u,node,_,_,nk,_,tm,_⟩ := x.wide n nw
    exact ⟨_,(tm.2 _ nk).1,s,t,u,(writes _ _ _).mpr node,(tm.2 _ nk).2⟩
  obtain ⟨f,fm,readf⟩ := select re fun n nw => by
    obtain ⟨s,t,u,node,_,_,nk,_,_,um⟩ := x.wide n nw
    exact ⟨_,(um.2 _ nk).1,s,t,u,(writes _ _ _).mpr node,(um.2 _ nk).2⟩
  refine ⟨b,f,bm,fm,?_⟩
  intro s t u hit
  obtain ⟨_,_,k,kw,_,tm,um⟩ := x.view _ _ _ hit
  constructor
  · intro z zt
    obtain ⟨i,ik,rfl⟩ := tm.1 _ zt
    have iw := M.omega_ord.1 _ kw _ ik
    obtain ⟨s',t',u',w,e⟩ := readb _ iw
    have h := (writes _ _ _).mp w
    obtain ⟨_,_,_,_,_,tm',_⟩ := x.view _ _ _ h
    have eq : M.app t i = M.app b i := same_value tm tm'
      ((x.compare _ _ _ _ _ _ hit h).imp And.left And.left) (tm.2 _ ik).2 e
    rw [eq]
    exact (bm.2 _ iw).2
  intro z zu
  obtain ⟨i,ik,rfl⟩ := um.1 _ zu
  have iw := M.omega_ord.1 _ kw _ ik
  obtain ⟨s',t',u',w,e⟩ := readf _ iw
  have h := (writes _ _ _).mp w
  obtain ⟨_,_,_,_,_,_,um'⟩ := x.view _ _ _ h
  have eq : M.app u i = M.app f i := same_value um um'
    ((x.compare _ _ _ _ _ _ hit h).imp And.right And.right) (um.2 _ ik).2 e
  rw [eq]
  exact (fm.2 _ iw).2

end Current
end Arena
end IU13B1.Neeman
