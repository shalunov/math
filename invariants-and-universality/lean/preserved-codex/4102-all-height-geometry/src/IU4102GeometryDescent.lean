import IU4102InfiniteGeometry
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- The same raw diagram supplies both interval maps. This implication
isolates the still separate simultaneous canonization problem. -/
theorem FixedDiagram.boundsFromCanonization (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r)
    (canon : Simultaneous w X₀ O R a) :
    (∃ L', ladder w a L') ∧
    ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
      ∀ C' E' Q', tower w a L' C' E' Q' →
        ∀ θ rules' U, ord θ → rules rules' θ → sub U θ → bounds Q' a θ rules' U :=
  h.transferFromInfinite H hw ad ha pa cnt lad tw (h.infiniteUpper H hw ad ha cnt lad tw)
    (h.infiniteLower H hw ad ha cnt lad tw zw zz tr) canon


end IU4102.Native
