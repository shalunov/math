import IU13BMountCurrentChain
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

def Writes (M : ZFCModel.{0}) (X s t u : M.obj) :=
  ∃ v z, v = M.ordered s t ∧ z = M.ordered v u ∧ M.mem z X

theorem writes (s t u : M.obj) : Writes M X s t u ↔ At M X s t u :=
  ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem Chain.wide (x : Chain M X p Γ Z) :
    ∀ n, M.mem n M.omega → ∃ s t u, At M X s t u ∧ ∃ k,
      M.mem k M.omega ∧ M.mem n k ∧ M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map u k Γ := by
  have get (s t u) (v : At M X s t u)
      (k) (kw : M.mem k M.omega) (tm : M.Map t k M.omega)
      (n) (_nw : M.mem n M.omega) (le : n = k ∨ M.mem n k) :
      ∃ a b c y, Writes M X a b c ∧ M.atPair b n y := by
    rcases le with rfl|nk
    · obtain ⟨a,b,c,q,y,e⟩ := longer x v tm kw
      exact ⟨a,b,c,y,(writes _ _ _).mpr q,e⟩
    exact ⟨s,t,u,_,(writes _ _ _).mpr v,(tm.2 _ nk).2⟩
  have wide : ∀ n, M.mem n M.omega → ∃ a b c y, Writes M X a b c ∧ M.atPair b n y := by
    refine M.induct (M.env X)
      (fun q => ∃ a b c y, Writes M (q 1) a b c ∧ M.atPair b (q 0) y)
      (by unfold Writes; sets16410) ?_ ?_
    · obtain ⟨s,t,u,v⟩ := x.first
      obtain ⟨_,_,k,kw,_,tm,_⟩ := x.view _ _ _ v
      have zw := M.laws.infinity.1.1
      apply get _ _ _ v k kw tm _ zw
      exact (M.omega_ord.2.2 _ _ zw kw).imp_right fun h =>
        h.resolve_right (M.laws.empty_spec _)
    rintro n nw ⟨s,t,u,y,h,e⟩
    have v := (writes s t u).mp h
    obtain ⟨_,_,k,kw,_,tm,_⟩ := x.view _ _ _ v
    have sw := M.laws.infinity.1.2 _ nw
    apply get _ _ _ v k kw tm _ sw
    have nk := (pair_domain tm e).1
    rcases M.omega_ord.2.2 _ _ sw kw with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    rcases (M.mem_succ _ _).mp gt with kn|rfl
    · exact (not_self M _ ((ord_mem M.omega_ord nw).1 _ kn _ nk)).elim
    exact (not_self M _ nk).elim
  intro n nw
  obtain ⟨s,t,u,y,h,e⟩ := wide _ nw
  have v := (writes _ _ _).mp h
  obtain ⟨_,_,k,kw,sm,tm,um⟩ := x.view _ _ _ v
  exact ⟨s,t,u,v,k,kw,(pair_domain tm e).1,sm,tm,um⟩

end Current
end Arena
end IU13B1.Neeman
