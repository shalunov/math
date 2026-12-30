import IU13BMountLosBool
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

def Varies (M : ZFCModel.{0}) (n C C' i : M.obj) :=
  ∀ j, M.mem j n → j ≠ i → M.app C j = M.app C' j

/-- Pointwise Skolem choice on the input side, for one formula family
and an internal tuple of κ-indexed functions. -/
def Resolves (M : ZFCModel.{0}) (Q κ n D i : M.obj) :=
  ∀ C, Columns M Q κ n C →
    ∃ C', Columns M Q κ n C' ∧ Varies M n C C' i ∧
      ∀ k, M.mem k κ → ∀ t u, M.Map t n Q → M.Map u n Q →
        RowAt M C k t → RowAt M C' k u →
        (∃ v, M.mem v D ∧ column M n Q t v i) → M.mem u D

theorem vary (r : Columns M Q κ n C) (hi : M.mem i n) (fq : M.mem f Q)
    (mf : M.Map f κ Q) :
    ∃ C', Columns M Q κ n C' ∧ Varies M n C C' i ∧ M.app C' i = f := by
  obtain ⟨C',m,off,e⟩ := change_at (a := i) r.family fq
  refine ⟨C',⟨m,?_⟩,off,e hi⟩
  intro j jn
  by_cases q : j = i
  · rw [q,e hi]
    exact mf
  rw [←off _ jn q]
  exact r.functions _ jn

theorem row_varies (r : Columns M Q κ n C) (r' : Columns M Q κ n C')
    (v : Varies M n C C' i) (ik : M.mem k κ)
    (mt : M.Map t n Q) (mu : M.Map u n Q) (a : RowAt M C k t) (b : RowAt M C' k u) :
    column M n Q t u i :=
  ⟨mt,mu,fun j jn ne => by rw [(row r ik mt).mp a j jn,(row r' ik mu).mp b j jn,v j jn ne]⟩

theorem seed_varies (p₀ : Plane M Q κ Λ E F H T R P G)
    (r : Columns M Q κ n C) (r' : Columns M Q κ n C')
    (v : Varies M n C C' i) (hi : M.mem i n) (al : M.mem a Λ)
    (ms : M.Map s n P) (q : SeedAt M C G a s) :
    ∃ t, column M n P s t i ∧ SeedAt M C' G a t := by
  have x := p₀.at_term (p₀.total (r'.family.2 _ hi).1 (r'.functions _ hi) al)
  obtain ⟨t,mt,off,e⟩ := change_at (a := i) ms x
  refine ⟨t,⟨ms,mt,off⟩,(seed p₀ r' al mt).mpr ?_⟩
  intro j jn
  by_cases u : j = i
  · subst j
    exact (e hi).symm
  rw [←off _ jn u,←v _ jn u]
  exact (seed p₀ r al ms).mp q _ jn
end Los
end IU13B1.Neeman
