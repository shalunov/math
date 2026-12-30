import IU13BMountTruthClosed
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

def ReadsTest (M : ZFCModel.{0}) (S p i y : M.obj) :=
  ∃ s, M.mem s S ∧ M.atPair s (num M 2) p ∧
    M.atPair s (num M 4) i ∧ M.atPair s (num M 5) y

/-- Use the least-family clause, rather than a truth predicate or a
standardness assumption, to locate the test in the larger stock. -/
theorem Local.read_inside (h : Local M X) (ax : M.mem A X)
    {w : Test M} (hw : AdmittedTest M w) (pa : M.mem p A) :
    ∃ S, M.mem S X ∧ ∀ i y, M.mem i A → M.mem y A →
      (ReadsTest M S p i y ↔ w A p i y) := by
  obtain ⟨k,g⟩ := hw
  let l := k+6
  let b := num M l
  have m₂ : M.mem (num M 2) b := num_lt M (show 2 < k+6 by omega)
  have m₄ : M.mem (num M 4) b := num_lt M (show 4 < k+6 by omega)
  have m₅ : M.mem (num M 5) b := num_lt M (show 5 < k+6 by omega)
  obtain ⟨U,_,u⟩ := h.all_codes (num_mem M l) ax
  obtain ⟨S,E,r,_,couple⟩ := g l (by unfold l; omega) A A U U u u
  obtain ⟨K,c,inside⟩ := h.truth_closed (num_mem M l) ax u
  refine ⟨S,(inside _ _ (couple K c)).1,?_⟩
  intro i y ia ya
  have read s (hs : M.mem s U) : M.mem s S ↔
      w A (M.app s (num M 2)) (M.app s (num M 4)) (M.app s (num M 5)) :=
    r.2 _ hs (fun j => M.app s (num M j)) (fun _ _ => rfl)
  constructor
  · rintro ⟨s,hs,e,f,g'⟩
    have m := (u _).mp (r.1 _ hs)
    have t := (read _ (r.1 _ hs)).mp hs
    rwa [map_at m e,map_at m f,map_at m g'] at t
  intro hit
  obtain ⟨s,ms,es⟩ := constant b pa
  obtain ⟨v,mv,ev,iv⟩ := change_at (a := num M 4) ms ia
  obtain ⟨t,mt,et,yt⟩ := change_at (a := num M 5) mv ya
  have e₂ : M.app t (num M 2) = p := by
    rw [←et _ m₂ (num_ne M (by decide)),←ev _ m₂ (num_ne M (by decide)),es _ m₂]
  have e₄ := (et _ m₄ (num_ne M (by decide))).symm.trans (iv m₄)
  have e₅ := yt m₅
  exact ⟨t,(read _ ((u _).mpr mt)).mpr (by rwa [e₂,e₄,e₅]),
    e₂ ▸ (mt.2 _ m₂).2,e₄ ▸ (mt.2 _ m₄).2,e₅ ▸ (mt.2 _ m₅).2⟩
end IU13B1.Neeman
