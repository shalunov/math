import Directed.Decay
import Edge.Receiver
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open LeastPredecessor.Internal

def resolution (q n : N M) := cp (S (S (plus n n))) q

theorem resolutionPC (P : Real M) (q : N M) : Computes (bit P) (resolution q) :=
  ((ident.add ident).succ.succ).pair (kon _)

theorem read_prefix (w : writes e X t n Y) (u : Finite.Implements X e (bit R)) :
    Agree Y R n := by
  intro i h
  obtain ⟨s,_,a,b⟩ := w i h
  exact ((u _ _).mp ⟨s,a,b⟩).symm

theorem trim_at {x : N M} (l : cp i x < n) (p : Agree Y R n) (a : At R i x) :
    At (trim n Y) i x := by
  intro k
  rw [trim_bit]
  split
  · rename_i b
    rw [p _ b];exact a _
  rename_i b
  exact iff_of_false (Ne.symm nz) (fun t => b (t.symm ▸ l))

theorem observed (c : Cyclic g D₀.prime) (v : hi r ≤ 1) (a : Encoding g D₀ X (expand g X))
    (f : Programs g D₀) (k : cell r (S (S (plus n n))) < m)
    (p : writes (D₀.sampler r) X t (resolution (D₀.prime r) n) Y) :
    observe g D₀.prime r (S (S (plus n n))) (trim (resolution (D₀.prime r) n) Y)
      (IU823FO.tab m (expand g X)) := by
  intro i h
  have w : cell r i < m := llt (cp_mono_left (cp_mono_right (.inr h) r) _) k
  have d := read_prefix p (f.neg _ _ a r v)
  have e := c.limit r i _ v (a.2.1 (cell r i))
  have b := (minus_spec e).1
  have l := graphAt (negPC g D₀.prime r (Computes.self a.1)).1 i
  rw [negRow,look_tab a.1 w]
  exact trim_at (cp_lt (tll (strictR i b) (by rw [comm i,comm _ (D₀.prime r)];exact monoR _ (.inr h)))) d l

theorem diffuse (c : Cyclic g D₀.prime) (v : hi r ≤ 1) (u : Moves g r)
    (f : Programs g D₀) (h : AE (fun Z => Encoding g D₀ Z (expand g Z))) :
    _root_.Edge.diffuse (D₀.sampler r) (resolution (D₀.prime r)) := by
  intro n t Y
  let b := S (S (plus n n))
  let d := S (cell r b)
  let a := resolution (D₀.prime r) n
  let z := trim a Y
  have s : Region M (fun X => writes (D₀.sampler r) X t a Y) :=
    fun x => _root_.Edge.writeD _ x (Num.const _) (Num.const _) (RV.const _)
  have w : Local t (fun X => writes (D₀.sampler r) X t a Y) :=
    fun _ _ e p => p.localize e
  have k : cell r b < d := next _
  exact finite_price s w (observe_family g D₀.prime r z b) (decay c v u z k)
    (h.mono fun _ a => observed c v a f k)

theorem samplers (c : Cyclic g D₀.prime) (p : Inside D₀.prime) (s : Inside D₀.sampler)
    (u : ∀ r, hi r ≤ 1 → Moves g r) (f : Programs g D₀)
    (h : AE (fun Z => Encoding g D₀ Z (expand g Z))) (P : Real M) :
    _root_.Edge.samplers D₀ P := by
  refine ⟨p,s,?_⟩
  intro n b l
  have v : hi (cp n b) ≤ 1 := by
    rw [hi_cp]
    rcases l with rfl|rfl
    · exact .inr (next _)
    exact refl _
  exact ⟨_,resolutionPC P _,diffuse c v (u _ v) f h⟩

end Product

end Directed
