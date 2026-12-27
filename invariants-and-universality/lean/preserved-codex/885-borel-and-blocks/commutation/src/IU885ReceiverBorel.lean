import IU885Borel
import IU851Indicator

/-! A same-membership-model receiver for §8.8.5 through fair-coin
commutation with actual Borel hulls. The zero–one theorem's graph of
a fair probability and its value on those hulls remain to be supplied. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W P A F B G H z U p q : M}
local instance laws (M : Type u) [lang.Structure M] [ZF M] : IU845.L.Structure M :=
  IU851.Join.membership845 (model M)

theorem projection845 (h : QuotientProjection Q p) :
    IU845.QuotientMap ωₘ (power ωₘ) Q p := by
  refine ⟨graph845 h.1,fun y a => (h.2.2 y a).1,fun y a => ?_⟩
  obtain ⟨_,f,t⟩ := h.2.2 y a
  obtain ⟨g,k,v⟩ := t
  have r : (fun x => IU845.E x (power ωₘ) ∧ IU845.At p x y) = (fun x => IU845.E x y) := by
    funext x
    apply propext
    exact ⟨fun u => (f x).mp u.2,fun u => ⟨(h.1.val ((f x).mpr u)).1,(f x).mpr u⟩⟩
  exact ⟨g,by rw [r]; exact graph845 k,v⟩

theorem ultra851 (h : Ultra Q W) : IU851.Ultra (model M) Q W := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨fun _ p => power_spec.mpr (a _ p),b,c,d,?_,?_⟩
  · intro X Y x y
    have t : IU851.meet (model M) X Y = cap X Y :=
      ZF.ext fun i => (IU851.mem_meet (M:=model M) X Y i).trans (mem_cap _ _ _).symm
    rw [t]
    exact e X Y x y
  · intro X v
    exact f X _ v (IU851.mem_compl (M:=model M) Q X)

def BorelSections (Q W : M) :=
  ∀ A, IU845.Relation (power ωₘ) Q A → ∃ G, G ∈ₘ W ∧
    ∀ q, q ∈ₘ G → ∃ B, IU845.Borel ωₘ (power ωₘ) B ∧
      FairNull ωₘ (fun r => r ∈ₘ B) ∧ ∀ r, r ∈ₘ power ωₘ →
      ¬(IU845.At A r q ↔ IU845.InRows Q W A r) → r ∈ₘ B

theorem borel_sections (ad : AD M) (u : Commutes Q W) : BorelSections Q W := by
  intro A t
  have sub : Sub A (prod (power ωₘ) Q) := fun p h => (prod_spec _ _ _).mpr (t p h)
  obtain ⟨H,G,l,e,v⟩ := u _ sub
  refine ⟨G,v,fun q a => ?_⟩
  have m := ((e _).mp a).2
  obtain ⟨N,d⟩ := separation (power ωₘ) (fun r => ¬(r ∈ₘ H ↔ edge A r q)) (by iu884_formula)
  have n : FairNull ωₘ (fun x => x ∈ₘ N) := by
    intro k hk
    obtain ⟨U,o,j,y⟩ := m _ hk
    exact ⟨U,o,fun r hr b => j r hr ((d _).mp b).2,y⟩
  obtain ⟨_,B,_,_,b,s,w⟩ := null_hull ad (fun _ r => ((d _).mp r).1) n
  refine ⟨B,b,w,fun r hr f => s _ ((d _).mpr ⟨hr,fun p => f ?_⟩)⟩
  exact p.symm.trans ((l r).trans (and_iff_right (power_spec.mp hr)))

/-- Scoped endpoint. The probability on Q is the binary indicator law.
This head does not assert a representing probability on tapes. -/
theorem internal_borel_commutation_8_8_5
    (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    IU845.ZF M ∧ IU845.Omega (ωₘ : M) ∧ IU845.AD (ωₘ : M) ∧
    IU845.Power ωₘ (power (ωₘ : M)) ∧ IU845.EmptySet (∅ₘ : M) ∧
    IU845.One ωₘ (IU851.Join.full (model M)) ∧
    ∃ D Q p : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      IU845.QuotientMap ωₘ (power ωₘ) Q p ∧
      ∀ F, MapOn F D Q → ∃ B, UniformSlices F B ∧
        (∀ b, Tape b → ∃ r x, Tape r ∧ Interleave b r x ∧ Computes x b ∧ StableAt F x) ∧
        ∀ W, Ultra Q W → MartinImage F Q W →
          IU845.UF Q W ∧ IU845.Complete ωₘ Q W ∧
          IU851.BinaryLaw (model M) Q (IU851.kappa (model M) Q W) ∧
          IU845.Indicator ∅ₘ (IU851.Join.full (model M)) Q W
            (IU851.Join.recode (model M) (IU851.kappa (model M) Q W)) ∧
          Commutes Q W ∧ BorelSections Q W := by
  have a := history_AD ad
  obtain ⟨D,Q,p,d,q,o,h⟩ := internal_quotient_commutation_8_8_5 M ad
  refine ⟨IU851.Join.host (model M),IU851.Join.sameOmega (model M),IU851.Join.ad845 a,
    (model M).power_spec _,zero,IU851.Join.one845 (model M),D,Q,p,d,q,o,projection845 o,
    fun F g => ?_⟩
  obtain ⟨B,u,l,c⟩ := h F g
  refine ⟨B,u,l,fun W w f => ?_⟩
  have v := ultra851 w
  have j := c W w f
  exact ⟨IU851.Join.ultrafilter v,IU851.Join.complete845 a v,
    ⟨IU851.kappa_probability a v,IU851.kappa_binary (M:=model M) Q W⟩,
    IU851.Join.lift_indicator (M:=model M) Q W,j,borel_sections ad j⟩

end InvariantsUniversality.Internal884.Q885
