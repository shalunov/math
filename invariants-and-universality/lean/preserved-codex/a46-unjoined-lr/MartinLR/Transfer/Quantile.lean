import MartinLR.Transfer.Crossing

/-! Quantize the increasing crossing probabilities. A jump query
decides which thresholds are ever attained. Reaching the last such
threshold leaves at most one unit of change in the chosen mesh. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

variable {d e p : Fn M} {q k u : N M}

def reaches (x : Real M) (n i q k s : N M) :=
  n≤s ∧ stretch k s ≤ stretch (observed x n i s) q
def fixed (x : Real M) (n i q s : N M) :=
  ∀ k, k < S (pow q) → (∃ t, reaches x n i q k t) → reaches x n i q k s

theorem reachesPC (l : TLe x O) (n : Computes (bit O) a) (i : Computes (bit O) b)
    (q : Computes (bit O) c) (k : Computes (bit O) d) (s : Computes (bit O) e) :
    Check (bit O) (fun j => reaches x (a j) (b j) (c j) (d j) (e j)) :=
  (Check.le n s).both (Check.le (shiftPC k s) (shiftPC (massPC l n s i) q))

theorem ever (x : Real M) (n : Computes (bit (jump x)) a) (i : Computes (bit (jump x)) b)
    (q : Computes (bit (jump x)) c) (k : Computes (bit (jump x)) d) :
    Check (bit (jump x)) (fun j => ∃ t, reaches x (a j) (b j) (c j) (d j) t) := by
  have e := jump_query (P:=fun j t => reaches x (lo j) (lo (hi j)) (lo (hi (hi j)))
    (hi (hi (hi j))) t) (reachesPC (Computes.self (bitIn x)) ident.left.left
      ident.left.right.left ident.left.right.right.left ident.left.right.right.right ident.right)
  simpa only [lo_cp,hi_cp] using e.pre (n.pair (i.pair (q.pair k)))

theorem fixedPC (x : Real M) (n : Computes (bit (jump x)) a) (i : Computes (bit (jump x)) b)
    (q : Computes (bit (jump x)) c) (s : Computes (bit (jump x)) d) :
    Check (bit (jump x)) (fun j => fixed x (a j) (b j) (c j) (d j)) := by
  apply checkEvery _ (shiftPC (kon 1) q).succ
  apply Finite.impliesPC (ever x (n.ap ident.left) (i.ap ident.left) (q.ap ident.left) ident.right)
  exact reachesPC (IU8114.le_jump x) (n.ap ident.left) (i.ap ident.left) (q.ap ident.left)
    ident.right (s.ap ident.left)

theorem within (d : reaches x n i q k s) : k ≤ pow q := by
  apply cancel_stretch (n:=s)
  have e := stretch_mono q (size_le (crossR x n i s) s)
  rw [pow,stretch_swap] at e
  exact ll d.2 e

theorem grows_mass (v : n≤s) (u : s≤t) (x : Real M) (i) :
    stretch (observed x n i s) (IU823FO.cut t s) ≤ observed x n i t := by
  unfold observed
  rw [←size_scale (crossR _ _ _ _) (steady x n i s),cut_eq u]
  exact size_mono (crossR _ _ _ _) (crossR _ _ _ _) _ (up _ _ _ _ _ v u)

theorem persist (d : reaches x n i q k s) (l : s≤t) : reaches x n i q k t := by
  refine ⟨ll d.1 l,?_⟩
  have w := stretch_mono (IU823FO.cut t s) d.2
  rw [←stretch_assoc,cut_eq l,stretch_swap] at w
  exact ll w (stretch_mono q (grows_mass d.1 l _ _))

theorem fixed_up (d : fixed x n i q s) (l : s≤t) : fixed x n i q t :=
  fun k b w => persist (d k b w) l

theorem peak (x : Real M) (n i q : N M) :
    ∃ k, (∃ t, reaches x n i q k t) ∧ ∀ u, (∃ t, reaches x n i q u t) → u≤k := by
  let P := fun k => ∃ t, reaches x n i q k t
  have d : LocalPred M P := (ever x (kon n) (kon i) (kon q) ident).localPred
  have b : Bounded P := ⟨S (pow q),fun _ ⟨_,w⟩ => ltS.mpr (within w)⟩
  exact maximum d b (f:=fun i => i) (graph_exists (Num.norm (V.root M)))
    ⟨0,n,refl _,by rw [zero_stretch]; exact zle _⟩

theorem exists_fixed (x : Real M) (n i q : N M) :
    ∃ s, n≤s ∧ fixed x n i q s := by
  obtain ⟨k,⟨s,a⟩,t⟩ := peak x n i q
  exact ⟨s,a.1,fun j _ b => ⟨a.1,ll (stretch_mono s (t j b)) a.2⟩⟩

end Settling
end MartinLR.Transfer

