import ConePlayClopen824
import DenseLusin824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed
namespace Brief824.Degree
open Relative
universe u
variable {M : Sets.{u}}

/-- For each internal precision, one real suffices to look up every output
off one open exceptional set, relative to any common upper oracle. -/
theorem coded_lookup (h : ZF M) (z : choice M) {f k : M.obj} (m : codedMap M f) (nk : nat M k) :
    ∃ c U, real M c ∧ smallOpen M U k ∧ ∀ x r, real M x → real M r → ¬openCover M U r →
      tle M c x → tle M r x → tle M (M.app f r) x := by
  obtain ⟨U,B,v,d,l,e⟩ := Lusin_approx (M:=modelOf h) h z m ⟨k,nk⟩
  obtain ⟨y,t⟩ := clopen_lookup (M:=modelOf h) h d l
  refine ⟨binary y,U,bit_graph_real (M:=modelOf h) h y,v,?_⟩
  intro x r rx rr g a b
  let s := streamReal (modelOf h) r
  have u : binary s = r := graph_streamReal (M:=modelOf h) h rr
  rw [← u] at g b ⊢
  have eq : binary (B s) = M.app f (binary s) := e s g
  rw [← eq]
  obtain ⟨D,w,j⟩ := binary_weave h y s
  exact tle_trans h (bit_graph_real (M:=modelOf h) h _) j.1 rx (t s)
    (weave_least h w j rx a b)

end Brief824.Degree
