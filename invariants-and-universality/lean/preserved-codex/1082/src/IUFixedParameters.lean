import IUFixedCalculus
import IUFixedPrefix
import IUFixedRaw
import IUFixedFraction

/-!
The arithmetic tables, cylinder operations and sets of rows, graphs and
derivations of the dyadic calculus are all sets in the ground model.
One transitive cover of the set of raw codes serves for every code.
-/

set_option autoImplicit false

namespace IU1082.Conventional.Calculus
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

theorem parameters {M : Z} (P : InternalForcing M) (hM : ModelsGround M) (B : BoundedOps M)
    (h : ∀ s ∈ rawSentences, s.Realize M []) (hp : ∀ s ∈ prefixSentences, s.Realize M []) :
    ∃ a : Data Z, Setup M a ∧ ∀ c : Code, c.raw ∈ M → c.raw ∈ a.D := by
  have hw := B.infinity
  have hz := P.down hw (nat_omega 0)
  have ho := P.down hw (nat_omega 1)
  have pool : ∀ s ∈ poolSentences, s.Realize M [] :=
    fun s hs => h s (List.mem_append.mpr (.inl hs))
  obtain ⟨X,hX,raw⟩ := raw_of_sentences P hM h hw
  obtain ⟨D,hD,hXD,tr⟩ := transitiveCover P (hM.checkFragment P) hX
  have trans : D.IsTransitive :=
    isTransitive_iff_mem_trans.mpr (fun {_ y} hxy hy => tr y hy _ hxy)
  obtain ⟨Q,hQ,frac,A,hA,T,hT,add,avg⟩ := fractions_of_sentences P hM pool B
  have hq0 := P.down hQ ((frac _).mpr ⟨origin,rfl⟩)
  have hq1 := P.down hQ ((frac _).mpr ⟨unit,rfl⟩)
  obtain ⟨L,hL,R,hR,children⟩ := snoc_of_sentences P hM hp pool hw
  obtain ⟨H,hH,bits⟩ := bits_of_sentences P hM hp pool hw
  obtain ⟨p,hp',pairing⟩ := pairTable P hM pool hw
  obtain ⟨Y,hY,rows⟩ := B.power _ (B.prod hw hQ)
  obtain ⟨K,hK,graphs⟩ := B.power _ (B.prod hD hY)
  obtain ⟨J,hJ,proofs⟩ := B.power _ (B.prod hw (B.prod hw hQ))
  let a : Data Z := ⟨ZFSet.omega,nat 0,nat 1,origin.code,unit.code,Q,A,T,L,R,H,p,D,Y,K,J⟩
  refine ⟨a, ⟨B,?_,rfl,rfl,rfl,rfl,rfl,frac,add,avg,children,bits,pairing,trans,rows,
    graphs,proofs⟩, ?_⟩
  · simp only [Data.params,a,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  · exact fun c hc => tr X hXD _ ((raw _).mpr ⟨hc,c,rfl⟩)

end IU1082.Conventional.Calculus
