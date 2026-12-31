import CohenInternal.Word
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Prescribed.Internal (OneGeneric)
open CohenWords.Internal

/- Only the input expressions are checked here. The three typed variables
   are the expansions of the source signatures, with no new declarations. -/
section
universe u
variable {M : Model.{u}} (ad : AD M) (A W G R : Real M) (n : N M)
variable (dense_cylinder : ∀ {P : Real M → Prop}, AD M → Region M P → Positive P →
  ∃ w U k, (∀ x, Agree (sample w) x (lo w) → ¬OpenAt U 0 x → P x) ∧
    ∀ n, lo w ≤ n →
      plus (stretch (times
        (plus (pow (S (S (S (S (S (S (0:N M))))))))
          (plus (pow (S (S (S (S (S (0:N M))))))) (pow (S (S (0:N M))))))
        (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k)
variable (generic_residual : ∀ X : Real M, ∃ B : Real M,
  Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
variable (recover : AD M → ∀ A G : Real M, OneGeneric A G →
  ∀ k, Thin (fun r => ¬ (∀ V Z, TLe V (join (join A G) r) → TLe Z (join (join A G) r) →
    MartinLof (join A V) Z → TLe G (join (join A V) Z) → TLe G (join A V))) k)
variable (g : OneGeneric A G) (r : WeakThree (join A G) R)
#check theorem_3_1 ad (fun {_} d p => dense_cylinder ad d p) A W n
#check lemma_3_3 ad (fun {_} d p => dense_cylinder ad d p) A W n
#check corollary_3_2 ad (fun {_} d p => dense_cylinder ad d p) generic_residual A
#check generic_weak (recover ad A G g) r
end
