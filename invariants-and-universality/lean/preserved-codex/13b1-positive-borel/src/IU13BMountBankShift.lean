import IU13BMountBankMatch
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

namespace Transfer
open Los
variable {D₀ D' C₀ C' S₀ S' I₀ I' U₀ U' V₀ V' : M.obj}
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
include d

theorem elementary_shift (cutZ : RegularCut M Z θ H' L) (r₀ : Issued M Y κ ρ E F)
    (p₀ : Plane M Z κ ρ E F H T₀ R₀ N G₀) (dec : Decoder M Z κ ρ E F l r)
    (p : Plane M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H) T R P G)
    (dec' : Decoder M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ l) (M.app σ r))
    (w : M.mem M.omega ρ) (z : Selects M Z κ) (q : Selects M Q (M.app σ κ))
    (u : OnTerms M Z N P ρ π σ G₀ G j) :
    Elementary M N P j := by
  refine ⟨u.map,u.inj,?_⟩
  intro n nw A B l₀ r₁ D E' gen s t sa tb fit
  obtain ⟨U₀,lz⟩ := M.map_space n Z
  obtain ⟨U',rq⟩ := M.map_space n Q
  obtain ⟨D₀,f₀,f⟩ := least_closed_factors l₀ lz r₁ gen
  obtain ⟨D',middle,f'⟩ := least_closed_factors lz rq r₁ f
  have h : ∀ H, Closed M n Z N U₀ A H → M.atPair H D₀ D := by
    intro H k
    obtain ⟨L,closed,read⟩ := reverse_family lz l₀ k
    exact read _ _ (f₀ L closed)
  have ms := (l₀ _).mp sa
  have mt := (r₁ _).mp tb
  obtain ⟨a,C,ar,c,reads⟩ := p₀.columns dec w nw ms
  have left := (seed p₀ c ar ms).mpr reads
  have right := d.seed_image nw c u ms mt fit ar left
  obtain ⟨S₀,I₀,h₀,e₀,m₀⟩ := Los.generated p₀ dec z nw lz l₀ h _ (array.mpr c)
  obtain ⟨S',I',h',e',m'⟩ := Los.generated p dec' q nw rq r₁ f' _ (array.mpr (d.columns_image nw c).1)
  have eq := d.match_slice nw c cutZ r₀ lz rq middle h₀ e₀ h' e' ar
  have a' := (d.issuer.mem_iff (d.fromIssuer.trans _ d.r _ ar) d.r).mpr ar
  exact ((m₀ _ ar _ ms left).symm.trans eq).trans (m' _ a' _ mt right)

end Transfer
end IU13B1.Neeman
