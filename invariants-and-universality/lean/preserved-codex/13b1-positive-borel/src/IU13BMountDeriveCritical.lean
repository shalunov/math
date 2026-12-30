import IU13BMountDeriveRegularCritical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)

variable (inc : Inaccessible M α) (lev : levels M α W) (ka : M.mem κ α)
    (el : Elementary M (M.app W α) Y j) (ty : M.isTrans Y) (move : M.mem κ (M.app j κ))
    (fixed : ∀ i, M.mem i κ → M.app j i = i)
include inc lev ka el ty move fixed

theorem inaccessible_critical : Inaccessible M κ := by
  obtain ⟨card,wk,cf⟩ := regular_critical inc lev ka el ty move fixed
  refine ⟨card,wk,cf,?_⟩
  intro a ak
  have ic : M.InfiniteCard κ := ⟨card,.inr wk⟩
  have pa : M.mem (M.power a) (M.app W κ) := by
    obtain ⟨b,bk,ab⟩ := larger ic ak
    refine (lev.2 _ (below_top ka) _).mpr ⟨b,bk,?_⟩
    intro z hz
    refine (lev.2 _ (below_top (inc.1.1.1 _ ka _ bk)) _).mpr ⟨a,ab,?_⟩
    exact fun _ h => lev.ordinals inc.1.1 (below_top (inc.1.1.1 _ ka _ ak)) _
      ((M.laws.power_spec _ _).mp hz _ h)
  have no : ¬ M.AtMost κ (M.power a) := by
    rintro ⟨f,mf,inj⟩
    obtain ⟨L,rel⟩ := M.relate (M.power a) κ (M.env f)
      (fun s => ∀ z, M.atPair (s 2) z (s 0) → z = s 1) (by sets16410)
    change M.Rel (M.power a) κ L (fun x y => ∀ z, M.atPair f z x → z = y) at rel
    obtain ⟨r,mr,h⟩ := select rel (by
      intro x _
      by_cases b : ∃ z, M.atPair f z x
      · obtain ⟨z,hit⟩ := b
        exact ⟨z,(pair_domain mf hit).1,fun u p => inj _ _ (pair_domain mf p).1
          (pair_domain mf hit).1 ((map_at mf p).trans (map_at mf hit).symm)⟩
      exact ⟨a,ak,fun z p => (b ⟨z,p⟩).elim⟩)
    have rk := rank_map_mem inc lev (lev.sub_top inc.1.1 (below_top ka) _ pa)
      (lev.ordinals inc.1.1 (at_top _ _) _ ka) mr
    obtain ⟨b,bk,bnd⟩ := critical_bound lev inc.1.1 ic ka ty el fixed move pa mr rk
    have edge := mf.2 _ bk
    have bb := bnd _ edge.1
    rw [← h _ edge.1 _ edge.2] at bb
    exact not_self M b bb
  obtain ⟨z,_,zk,h⟩ := below_cardinal card no
  exact ⟨z,zk,h⟩

end Derived
end IU13B1.Neeman
