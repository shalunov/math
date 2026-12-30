import IU13BMountLosSelect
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

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

theorem sequences (cf : M.Cofinality θ θ) (w : M.mem M.omega θ) (h : levels M θ H)
    (kt : M.mem κ θ) : ∀ f, M.Map f κ (M.app H θ) → M.mem f (M.app H θ) := by
  intro f m
  obtain ⟨R,r⟩ := M.relate κ θ (push H (M.env f))
    (fun u => ∃ x A, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) (u 1) A ∧ M.mem x A)
    (by sets16410)
  change M.Rel κ θ R (fun i b => ∃ x A, M.atPair f i x ∧ M.atPair H b A ∧ M.mem x A) at r
  obtain ⟨s,ms,g⟩ := select r (by
    intro i iw
    obtain ⟨b,hb,l⟩ := (h.2 _ (at_top _ _) _).mp (m.2 _ iw).1
    have k := regular_limit cf w _ hb
    exact ⟨_,k,_,_,(m.2 _ iw).2,(h.1.choose_spec.2 _ (below_top k)).2,
      (h.2 _ (below_top k) _).mpr ⟨b,at_top M b,l⟩⟩)
  have b : ∃ a, M.mem a θ ∧ ∀ i, M.mem i κ → M.mem (M.app s i) a := by
    by_contra bad
    apply cf.2.2 _ kt
    refine ⟨s,ms,fun x hx => ?_⟩
    by_contra no
    refine bad ⟨x,hx,fun i iw => ?_⟩
    rcases cf.1.1.2.2 x _ hx (ms.2 _ iw).1 with q|q|q
    · exact (no ⟨i,iw,.inl q⟩).elim
    · exact (no ⟨i,iw,.inr q⟩).elim
    exact q
  obtain ⟨a,ha,v⟩ := b
  have m' : M.Map f κ (M.app H a) := by
    refine ⟨m.1,fun i iw => ⟨?_,(m.2 _ iw).2⟩⟩
    obtain ⟨x,A,y,u,t⟩ := g i iw
    rw [←map_at m y,←map_at h.1.choose_spec u] at t
    exact h.mono cf.1.1 (below_top ha) (v i iw) _ t
  have z := initial cf w h
  have k := (h.2 _ (at_top _ _) _).mpr ⟨_,kt,h.ordinals cf.1.1 (below_top kt)⟩
  have t := (h.2 _ (at_top _ _) _).mpr ⟨a,ha,fun _ x => x⟩
  obtain ⟨U,u⟩ := M.map_space κ (M.app H a)
  exact z.trans _ (Lift.rank_tuples cf.1.1 (regular_limit cf w) h k t u) _ ((u _).mpr m')

theorem initial_selects (cf : M.Cofinality θ θ) (w : M.mem M.omega θ) (h : levels M θ H)
    (kt : M.mem κ θ) : Selects M (M.app H θ) κ :=
  selects_from_closure (initial cf w h).nat (sequences cf w h kt)

theorem initial_embedding (cf : M.Cofinality θ θ) (w : M.mem M.omega θ) (h : levels M θ H)
    (kt : M.mem κ θ)
    (p : Plane M (M.app H θ) κ Λ E F H' T R P G)
    (dec : Decoder M (M.app H θ) κ Λ E F l r) (al : M.mem a Λ) :
    ∃ i, Elementary M (M.app H θ) P i ∧ Constants M (M.app H θ) κ G a P i := by
  obtain ⟨i,c⟩ := p.constants al
  exact ⟨i,elementary p dec (initial_selects cf w h kt) al c,c⟩
end Los
end IU13B1.Neeman
