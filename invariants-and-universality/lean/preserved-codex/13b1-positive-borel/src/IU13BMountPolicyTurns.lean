import IU13BMountPolicyBoard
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
variable {H₀ D₀ : M.obj} (q : Board M H₀ I Z Clock D₀ R₀ E raw P T J)
include q

theorem Board.history (hh : M.mem h H₀) :
    M.mem (M.ordered M.empty h) P ∧ M.mem (M.ordered M.empty h) T := by
  have p := (q.pos _).mpr (.inl ⟨h,hh,rfl⟩)
  exact ⟨p,(q.turn _).mpr ⟨p,.inl ⟨_,rfl⟩⟩⟩

theorem Board.answer (hi : M.mem i I) :
    M.mem (M.ordered M.one i) P ∧ ¬M.mem (M.ordered M.one i) T := by
  refine ⟨(q.pos _).mpr (.inr (.inl ⟨_,hi,rfl⟩)),?_⟩
  intro h
  rcases ((q.turn _).mp h).2 with ⟨_,e⟩|⟨_,_,_,_,_,_,e,_⟩
  · exact (tags M).1 (ordered_inj (M := M) e).1.symm
  exact (tags M).2.2 (ordered_inj (M := M) e).1

theorem Board.post (zz : M.mem z Z) : M.mem (M.ordered M.two z) P :=
  (q.pos _).mpr (.inr (.inr ⟨_,zz,rfl⟩))

theorem Board.post_turn (zz : M.mem (M.ordered h p) Z) :
    M.mem (M.ordered M.two (M.ordered h p)) T ↔
    ∃ k l, M.atPair Clock k l ∧ M.atPair D₀ h (M.succ l) := by
  rw [q.turn,and_iff_right (q.post zz)]
  constructor
  · rintro (⟨_,e⟩|⟨a,b',_,n,k,l,e,rfl,hn,kl,prop⟩)
    · exact ((tags M).2.1 (ordered_inj (M := M) e).1.symm).elim
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (ordered_inj (M := M) e).2
    have e' := M.laws.ext n (M.succ l) fun i => (prop i).trans (M.mem_succ _ _).symm
    exact ⟨_,_,kl,e' ▸ hn⟩
  rintro ⟨k,l,kl,hn⟩
  exact .inr ⟨_,_,_,_,_,_,rfl,rfl,hn,kl,M.mem_succ _⟩

theorem Board.odd (c : GStarBinaryClock M Clock) (kw : M.mem k M.omega)
    (zz : M.mem (M.ordered h p) Z) (hh : M.atPair D₀ h (M.succ (M.app Clock k))) :
    M.mem (M.ordered M.two (M.ordered h p)) T :=
  (q.post_turn zz).mpr ⟨_,_,(c.1.2 _ kw).2,hh⟩

theorem Board.even (c : GStarBinaryClock M Clock) (kw : M.mem k M.omega)
    (zz : M.mem (M.ordered h p) Z) (m : M.Map D₀ H₀ M.omega)
    (hh : M.atPair D₀ h (M.app Clock k)) :
    ¬M.mem (M.ordered M.two (M.ordered h p)) T := by
  intro odd
  obtain ⟨j,l,jl,hl⟩ := (q.post_turn zz).mp odd
  rw [←map_at c.1 jl] at hl
  exact c.slots_distinct.2 _ _ kw (pair_domain c.1 jl).1 ((map_at m hh).symm.trans (map_at m hl))

end Policies
end Arena
end IU13B1.Neeman
