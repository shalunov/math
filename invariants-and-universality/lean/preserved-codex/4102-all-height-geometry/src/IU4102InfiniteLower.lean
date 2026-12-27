import IU4102FreeInduction
import IU4102FreeRecovery
import IU4102InfiniteUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



/-- The map into a single early class is internal, also when the offset
equals the full target cut. The construction uses the original evaluator. -/
theorem FixedDiagram.allOffsetPlacement (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O z u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r)
    (uv : u ∈ v) (va : le v a) (td : tail u v d) :
    RelativePlacing X₀ R C E u v d := by
  obtain ⟨f,S,C',E',Q',g,e,D₀,T,U,J₀,c,m,ass⟩ :=
    h.freeAssembly H hw ad ha cnt lad tw zw zz tr uv va td
  refine ⟨m,ass.raw,?_⟩
  intro x y D D' xd yd
  have early := ass.early x y D D' xd yd
  obtain ⟨t,X,I,J,xt,run⟩ := ass.run x D xd
  obtain ⟨t',Y,I',J',yt,run'⟩ := ass.run y D' yd
  have p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' :=
    ⟨h.toFixedBank,hw,ha,lad,tw,ass.free,ass.tower',ass.zero,tr,ass.reserve,
      ass.anchor,ass.good,ass.dom,run,run'⟩
  exact ⟨early,(ass.codes.reflects x y t t' xt yt).symm.trans
    (h.readFreeLinks H hw ha lad ass.free ass.tower' zz ass.dom tr run run' early
      (p.links H) (p.swap.links H))⟩

theorem FixedDiagram.infiniteLower (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (zw : z ∈ w) (zz : void z)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r) :
    InfiniteLower w a X₀ R C E :=
  fun _ _ _ uv va td _ => h.allOffsetPlacement H hw ad ha cnt lad tw zw zz tr uv va td


end IU4102.Native
