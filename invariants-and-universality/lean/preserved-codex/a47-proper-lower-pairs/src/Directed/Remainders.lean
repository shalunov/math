import Directed.PrimePairs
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

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

def pack (n x y : N M) := plus (times x n) y

def Splits (n x z : N M) := hi z < n ∧ pack n (lo z) (hi z) = x

theorem splits_exists (x : N M) (v : 0 < n) : ∃ z, Splits n x z := by
  let i := after x n
  have a : x < times i n := (after_spec x v).1
  rcases casesN i with e|⟨k,e⟩
  · rw [e,times0] at a;exact (lt0 _ a).elim
  rw [e,timesS] at a
  have b : times k n ≤ x := by
    apply (total _ _).resolve_right
    intro h
    have q := (after_spec x v).2
    change times i n ≤ _ at q
    rw [e,timesS,comm _ n,comm x n] at q
    exact nlt (drop_add q) h
  obtain ⟨r,t⟩ := apart b
  rw [t] at a
  have p : r < n := (split_lt _ _).resolve_right (fun u => nlt (monoR _ u) a)
  exact ⟨cp k r,by simp only [Splits,lo_cp,hi_cp,pack];exact ⟨p,t.symm⟩⟩

theorem before (v : j < n) (l : i < k) (m : N M) : pack n i j < pack n k m := by
  have p := Grid.scaled_mono (Sle.mpr l) n
  rw [timesS] at p
  exact tll (strictR _ v) (ll p (leP _ _))

theorem pack_inj (v : j < n) (w : m < n) (h : pack n i j = pack n k m) :
    i = k ∧ j = m := by
  have a := anti ((total i k).resolve_right (fun u => ne_of_lt (before w u j) h.symm))
    ((total k i).resolve_right (fun u => ne_of_lt (before v u m) h))
  subst k
  exact ⟨rfl,cancel h⟩

theorem packed (l : i < k) (v : j < n) : pack n i j < times k n := by
  have p := before v l 0
  unfold pack at p
  rwa [p0] at p

def splitAt (n x : N M) := minim (Splits (S (IU823FO.pred n)) x)

theorem split_check (v : Computes o a) (w : Computes o b) (u : Computes o c) :
    Check o (fun i => Splits (a i) (b i) (c i)) :=
  (Check.lt u.right v).both (Check.eq ((factorPC u.left v).add u.right) w)

theorem split_min (n x : N M) :
    Machine.Smallest (Splits (S (IU823FO.pred n)) x) (splitAt n x) :=
  min_spec ((split_check (o:=Null M) (kon _) (kon _) ident).localPred)
    (splits_exists x (ltS.mpr (zle _)))

theorem splitPC (v : Computes o a) (w : Computes o b) :
    Computes o (fun i => splitAt (a i) (b i)) := by
  apply Computes.search (split_check (v.ap ident.left).prev.succ (w.ap ident.left) ident.right)
  intro i
  simp only [lo_cp,hi_cp,ne_eq,zero_test]
  exact split_min _ _

theorem split_spec (v : 0 < n) (x : N M) : Splits n x (splitAt n x) := by
  have h := (split_min n x).1
  rcases casesN n with rfl|⟨i,rfl⟩
  · exact (ir _ v).elim
  rwa [pred_s] at h

def block (n x : N M) := lo (splitAt n x)
def offset (n x : N M) := hi (splitAt n x)

theorem split_pack (v : j < n) (i : N M) :
    block n (pack n i j) = i ∧ offset n (pack n i j) = j :=
  let b := split_spec (llt (zle _) v) (pack n i j)
  pack_inj b.1 v b.2

theorem unpack_bound (v : 0 < n) (h : i < times k n) :
    block n i < k ∧ offset n i < n := by
  have b := split_spec v i
  refine ⟨(split_lt _ _).resolve_right ?_,b.1⟩
  intro l
  exact nlt (ll (Grid.scaled_mono l n) (ll (leP _ (offset n i)) (.inl b.2))) h

end Letter

end Product

end Directed
