import IU13BMountPolicyCodeEquippedGames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000

theorem range_level (inc : Inaccessible M δ) (lev : levels M δ W)
    (kd : M.mem κ δ) (sub : M.sub D κ) (gm : M.Map g D X)
    (small : ∀ i, M.mem i D → M.mem (M.app g i) (M.app W δ)) :
    ∃ β, M.mem β δ ∧ M.mem κ β ∧ ∀ i, M.mem i D → M.mem (M.app g i) (M.app W β) := by
  obtain ⟨U,hU⟩ := M.relate D δ (push W (M.env g))
    (fun u => ∃ x A, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) (u 1) A ∧ M.mem x A)
    (by sets16410)
  change M.Rel D δ U (fun i b => ∃ x A, M.atPair g i x ∧ M.atPair W b A ∧ M.mem x A) at hU
  obtain ⟨t,tm,read⟩ := select hU (by
    intro i id
    obtain ⟨b,hb,l⟩ := (lev.2 _ (at_top _ _) _).mp (small _ id)
    have k := regular_limit inc.2.2.1 inc.2.1 _ hb
    exact ⟨_,k,_,_,(gm.2 _ id).2,(lev.1.choose_spec.2 _ (below_top k)).2,
      (lev.2 _ (below_top k) _).mpr ⟨b,at_top M b,l⟩⟩)
  obtain ⟨a,ad,bound⟩ := small_bound inc ⟨κ,kd,sub_bound sub⟩ tm
  obtain ⟨β,bd,kb,ab⟩ := IU13B1.Dom.above_both inc kd ad
  refine ⟨β,bd,kb,?_⟩
  intro i id
  obtain ⟨x,A,y,v,h⟩ := read i id
  rw [←map_at gm y,←map_at lev.1.choose_spec v] at h
  exact lev.mono inc.1.1 (below_top bd) ((ord_mem inc.1.1 bd).1 _ ab _ (bound _ id)) _ h

end Derived
end IU13B1.Neeman
