import IU13BMountBankDiagonal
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


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem across_iff (p : Local M X) (nw : M.mem n M.omega) (l₀ : codes M n X A)
    (cx : M.mem C X) (kx : M.mem κ X) (sx : M.mem S X) (sk : M.sub S κ) :
    Across M A D X (push C (push κ (M.env S))) ↔ Los.TruthSlice M X κ n C D S := by
  constructor
  · intro a
    refine ⟨sx,sk,?_⟩
    intro k ik t mt r
    have k₀ := p.trans _ kx _ ik
    have t₀ := p.rows _ nw _ mt
    exact a k k₀ ik t t₀ ((l₀ _).mpr mt) ((diagonal p.trans cx k₀ t₀).mpr r)
  intro s k k₀ ik t t₀ ta r
  exact s.2.2 _ ik _ ((l₀ _).mp ta) ((diagonal p.trans cx k₀ t₀).mp r)

theorem carry_slice (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E)
    (cx : M.mem C X) (kx : M.mem κ X) (a : Los.TruthSlice M X κ n C D S) :
    Los.TruthSlice M Y (M.app j κ) n (M.app j C) E (M.app j S) := by
  obtain ⟨r,hr⟩ := prepare M
  obtain ⟨t,ht⟩ := extra (diagonal_adm M)
  have rr := hr (max r t) (le_max_left _ _)
  have tr : Space M (max r t) (fun Z v => Diagonal M Z (v 0) (v 3) (v 4)) := ht (max r t) (le_max_right _ _)
  have s := (across_iff p nw l₀ cx kx a.1 a.2.1).mpr a
  have u := (e.sub_iff p.trans q.trans a.1 kx).mpr a.2.1
  apply (across_iff q nw r₀ (e.1.2 _ cx).1 (e.1.2 _ kx).1 (e.1.2 _ a.1).1 u).mp
  exact (carry (p₁ := Across M A D) (p₂ := Across M B E) p q e _ rr.high
    (fun b => rr.across b tr nw l₀ r₀ gen) cx kx a.1).mp s

theorem unique (p : Local M X) (nw : M.mem n M.omega)
    (cols : Columns M X κ n C)
    (a : Los.TruthSlice M X κ n C D S) (b : Los.TruthSlice M X κ n C D T) :
    S = T := by
  have onK i (ik : M.mem i κ) : M.mem i S ↔ M.mem i T := by
    obtain ⟨t,h,g⟩ := Los.point cols p.trans (p.rows _ nw _ cols.family) ik
    exact (a.2.2 _ ik _ h g).trans (b.2.2 _ ik _ h g).symm
  exact M.laws.ext _ _ (fun i =>
    ⟨fun is' => (onK _ (a.2.1 _ is')).mp is',fun it => (onK _ (b.2.1 _ it)).mpr it⟩)

end Bank
end IU13B1.Neeman
