import IU885Recovery

/-! §8.8.5 up to fair-coin commutation. The selected cone thresholds
are computed by the same oracle code on almost all inputs. Anchor the
unary slice above the base of a putative cone of failed tests. Its
constant value must then satisfy that very test. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {F D Q H A B G E b W C : M}

def Recovered (G b c r : M) :=
  ∀ a x t, Interleave c b a → Interleave a r x → edge G r t → Computes x t

theorem uniform_reader (v : Readout G C) :
    ∃ c, Tape c ∧ ∀ b, FairAE ωₘ (Recovered G b c) := by
  obtain ⟨L,u⟩ := series v
  obtain ⟨c,h⟩ := table u
  refine ⟨c,h.1,fun b k hk => ?_⟩
  obtain ⟨K,l⟩ := u.1.2.1 _ hk
  obtain ⟨U,o,a,d⟩ := (u.2 _ _ l).2.2
  refine ⟨U,o,fun r hr n => a r hr (fun m => n ?_),d⟩
  exact fun _ _ _ j z e => recovery v u h j z l m e

theorem matches_above (s : UniformSlices F B)
    (v : Readout G C) (e : Selected F A H G E) (b : M) :
    ∃ x d q, Tape x ∧ Computes x b ∧ DegreeOf x d ∧ edge F d q ∧ Matches H A q := by
  obtain ⟨c,_,h⟩ := uniform_reader v
  obtain ⟨a,j⟩ := interleave_exists c b
  obtain ⟨q,u⟩ := s.1.2.1 _ (power_spec.mpr j.1)
  have l := ((s.2 _ _).mp u).2
  obtain ⟨S,k⟩ := bank_exists (M:=M) (num 4)
  obtain ⟨_,_,⟨x,d,o,p,r⟩,_⟩ := overlap k (heavy_of_fair k l) (heavy_of_fair k l)
  refine ⟨x,d,q,o.1,middle_projection j o,p,r,?_⟩
  apply fair_mono (fair_inter l (fair_inter e.2.1 (h b)))
  rintro y hy ⟨⟨z,d',i,m,n⟩,a',h'⟩
  obtain ⟨t,f⟩ := v.1.2.1 _ (power_spec.mpr hy)
  exact e.2.2 y t a' f z d' q i.1 (h' a z t j i f) m n

theorem image_commutes (ad : AD M) (s : UniformSlices F B)
    (g : MapOn F D Q) (w : Ultra Q W) (p : MartinImage F Q W) :
    Commutes Q W := by
  by_contra k
  obtain ⟨A,H,b,_,u,_,i⟩ := failure_base w p k
  obtain ⟨_,_,_,a,e⟩ := threshold_readout ad g w p u
  obtain ⟨x,d,q,t,c,o,h,r⟩ := matches_above s a e b
  exact i x d q t c o h r

/-- Same-model receiver, cofinal stability, and fair-coin commutation.
Representation and the later claims of §8.8.5 are outside this head. -/
theorem receiver_and_fair_commutation_8_8_5
    (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q : M, Degrees D ∧ Classes Q ∧ ∀ F, MapOn F D Q →
      ∃ B, UniformSlices F B ∧
        (∀ b, Tape b → ∃ r x, Tape r ∧ Interleave b r x ∧ Computes x b ∧ StableAt F x) ∧
        ∀ W, Ultra Q W → MartinImage F Q W → Commutes Q W := by
  obtain ⟨D,Q,s,c,h⟩ := receiver_8_8_5 M ad
  refine ⟨D,Q,s,c,fun F g => ?_⟩
  obtain ⟨B,u,l⟩ := h F g
  exact ⟨B,u,l,fun _ w p => image_commutes ad u g w p⟩

end InvariantsUniversality.Internal884.Q885
