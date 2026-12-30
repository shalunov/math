import IU13BMountLosShift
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

variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem shift_witness (dec : Decoder M Q κ Λ E F l r)
    (r₀ : Columns M Q κ n C) (al : M.mem a Λ)
    (sa : SeedAt M C G a s) (hi : M.mem i n) (v : column M n P s t i) :
    ∃ c I C', M.mem c Λ ∧ M.atPair F l I ∧ M.atPair I c a ∧
      Columns M Q κ n C' ∧ SeedAt M C' G c t ∧
      ∀ k, M.mem k κ → ∀ x y, M.Map x n Q → M.Map y n Q →
        RowAt M C (M.app l k) x → RowAt M C' k y → column M n Q x y i := by
  obtain ⟨ms,mt,e⟩ := v
  obtain ⟨f,b,fq,mf,bl,ft⟩ := p₀.total_term (mt.2 _ hi).1
  obtain ⟨c,I,J,cl,fi,fj,ca,cb⟩ := dec.cover _ _ al bl
  obtain ⟨U,u,h,d⟩ := shift p₀ dec.left dec.fst fi ca cl al r₀ ms sa
  obtain ⟨g,gq,mg,eg,_⟩ := p₀.reindex dec.right dec.snd fj cb cl bl fq mf
  obtain ⟨C',r₁,z,j⟩ := vary u hi gq mg
  refine ⟨_,_,_,cl,fi,ca,r₁,(seed p₀ r₁ cl mt).mpr ?_,?_⟩
  · intro k kn
    by_cases q : k = i
    · subst k
      rw [j]
      exact eg.trans ft
    rw [←z _ kn q,←e _ kn q]
    exact (seed p₀ u cl ms).mp h _ kn
  intro k ik x y mx my a' b'
  refine ⟨mx,my,?_⟩
  intro j' jn ne
  rw [(row r₀ (dec.fst.2 _ ik).1 mx).mp a' j' jn,(row r₁ ik my).mp b' j' jn,
    ←z _ jn ne,d _ ik _ jn]
end Los
end IU13B1.Neeman
