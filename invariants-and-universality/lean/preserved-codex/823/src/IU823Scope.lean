import IU823NoI
import IU823Cone
import IU823Strategies

open IU16410
noncomputable section
namespace IU823FO
universe u
open Classical

/-- Eventual membership in ideals, §8.2.3. The field is a single internal
graph on all binary reals. Its values may vary on equivalent inputs. -/
theorem printed_eventual_membership_8_2_3
    (M : Model.{u}) (ad : AD M)
    (I : Real M → M.obj) (internal : Field I)
    (hsub : ∀ x d, M.mem d (I x) → ∃ a : Real M, d = degree a)
    (hne : ∀ x, ∃ a : Real M, M.mem (degree a) (I x))
    (hdown : ∀ x a b : Real M,
      TLe a b → M.mem (degree b) (I x) → M.mem (degree a) (I x))
    (hjoin : ∀ x a b : Real M,
      M.mem (degree a) (I x) → M.mem (degree b) (I x) →
      M.mem (degree (join a b)) (I x))
    (heventual : ∀ r : Real M, ∃ b : Real M, ∀ x,
      TLe b x → M.mem (degree r) (I x)) :
    ∃ c : Real M, ∀ x, TLe c x → M.mem (degree x) (I x) := by
  clear hsub hne
  obtain ⟨W,hW,e⟩ := game_set internal
  rcases ad W hW with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · apply False.elim
    apply noI I heventual s hs
    intro p q hp hq hf
    exact (e p q hp hq).mp ((win p q hp hq (by simpa only [ite_true] using hf)).mpr trivial)
  · apply cone I hdown hjoin s hs
    intro p q hp hq hf hb
    exact (win p q hp hq (by simpa only [ite_false,Boards.Played] using hf)).mp ((e p q hp hq).mpr hb)

end IU823FO
#check (IU823FO.printed_eventual_membership_8_2_3 : ∀ M : IU823FO.Model, IU823FO.Printed M)
#print axioms IU823FO.printed_eventual_membership_8_2_3
