import MomentLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {Q R S f g w T U p P a Z τ σ d L x : M.obj}

structure DirectStage (Q R S f g w P a Z τ θ L : M.obj) : Prop where
  size : M.AtMost Z (M.power M.K)
  roster : Records M Q R f g w P a Z
  sum : Restricted D M.K Z
  abelian : Abelian D
  scales : ScalesRecords D R Z τ
  identities : ScalarLaws D Q R f g w τ
  signed : SignedAction D Q R S τ θ
  powers : MomentRows D R Z P L
  support : ∀ x, M.mem x D.carrier →
    ∃ Y, SupportOf M Z Q (M.app L x) Y ∧ FiniteSet M Y ∧ (Y = M.empty ↔ x = D.id)
  law : ∀ x y i, M.mem x D.carrier → M.mem y D.carrier → M.mem i Z →
    CoordinateLaw M f L i x y (joinVal M τ a (D.prod x y))
      (joinVal M τ a (D.prod x (D.inverse y)))
  axis : ∀ (G : GroupCode M) σ d, M.mem (recordAt G σ d) Z →
    ∃ j, Axis D G Z (M.ordered σ d) j ∧
      (∀ u x, M.mem u R → M.mem x G.carrier →
        M.app j (joinVal M σ u x) = joinVal M τ u (M.app j x)) ∧
      ∀ x, M.mem x G.carrier →
        M.app (M.app L (M.app j x)) (recordAt G σ d) = M.app P (M.app d x) ∧
        ∀ i, M.mem i Z → i ≠ recordAt G σ d → M.app (M.app L (M.app j x)) i = Q
  receives : ∀ (G : GroupCode M) σ d, NormSpace G Q R f g w σ d → Definite G Q d →
    DensityLE G d M.K → MidpointLaw G d f P σ a → DirectCopy D G Z R σ d τ

theorem simultaneous (gch : M.GCH) (c : Coefficients M Q R f g w) (s : SignedLine M Q R S)
    (e : Exponent M Q R T U p f P) (small : Below M R) (ha : M.mem a R) :
    ∃ D : GroupCode M, ∃ Z τ θ L, DirectStage D Q R S f g w P a Z τ θ L := by
  obtain ⟨Z,sz,r⟩ := norm_roster gch c e small ha
  obtain ⟨D,j,ab⟩ := norm_direct_sum r
  obtain ⟨τ,l⟩ := direct_action D r j
  obtain ⟨θ,v⟩ := signed_action D s l.1
  obtain ⟨L,m⟩ := coordinate_powers D r j e
  refine ⟨D,Z,τ,θ,L,sz,r,j,ab,l,direct_laws D c r j l,v,m,
    fun _ hx => moment_support D e r j m hx,
    fun _ _ _ hx hy hi => moment_law D r j l ha m hx hy hi,?_,
    fun G _ _ => direct_copy D G r j l (M.ground_sequences gch) ha⟩
  intro G σ d h
  obtain ⟨i,k⟩ := norm_axis D G r j h
  exact ⟨i,k,fun _ _ hu hx => axis_scale D G r j l h k hu hx,
    fun _ hx => moment_axis D G e r j m h k hx⟩

/-- Two constructions with exactly the same cuts, coefficients,
    exponent, and midpoint. A norm on the finite-support sum has
    not yet been constructed. -/
theorem internal_direct_stage (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R S A f g w half two T U, Fractions M Q ∧ Coefficients M Q R f g w ∧
      SignedLine M Q R S ∧ Magnitude M S R A ∧ Below M R ∧ Below M S ∧
      M.mem half R ∧ (∀ r, M.mem (frac r) half ↔ Strict (reciprocal (twoRadius M)) r) ∧
      M.mem two R ∧ (∀ r, M.mem (frac r) two ↔ Strict (twoRadius M) r) ∧
      RowPowers M Q T U ∧
      ∀ p, M.mem p R → M.sub p two → p ≠ two →
      ∃ P, Exponent M Q R T U p f P ∧
      (∃ D : GroupCode M, ∃ Z τ θ L, DirectStage D Q R S f g w P half Z τ θ L) ∧
      ∀ (G : GroupCode M) σ d, NormSpace G Q R f g w σ d → MidpointLaw G d f P σ half →
        ∃ E : GroupCode M, ∃ τ θ e t z,
          CompleteHost G E Q R S A f g w σ d τ θ e t z ∧
          MidpointLaw E e f P τ half ∧ MidpointLaw E e f P θ (M.ordered M.empty half) := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,m,k,j,h,v,y,o,u,all⟩ :=
    internal_clarkson M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,m,k,j,h,v,y,o,u,?_⟩
  intro p hp l ne
  obtain ⟨P,ex,t⟩ := all p hp l ne
  refine ⟨P,ex,simultaneous gch c s ex k h,?_⟩
  intro G σ d n law
  obtain ⟨E,τ,θ,e,b,z,host,a1,a2,_⟩ := t G σ d n law
  exact ⟨E,τ,θ,e,b,z,host,a1,a2⟩

end IU1796.History
