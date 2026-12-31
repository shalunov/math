import LeastPredecessor.Internal.Test
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {X Y : N M → Real M} {e g : N M}

def input (A G r : Real M) := join (join A G) r

def fits (d : N M) (x : Real M) (t h : N M) (y : Real M) :=
  ∀ i, i < h → ∀ v, v < S 1 → out d x t i v → bit y i = v

theorem fitsPC (d : N M) (x : Digits B X) (t : Computes (bit B) a)
    (h : Computes (bit B) b) (y : Digits B Y) :
    Check (bit B) (fun i => fits d (X i) (a i) (b i) (Y i)) := by
  unfold fits
  apply checkEvery _ h
  apply checkEvery _ (kon (S 1))
  exact impliesPC (outPC d (x.pre ident.left.left) (t.ap ident.left.left) ident.left.right ident.right)
    (Check.eq (y.get ident.left.left ident.left.right) ident.right)

theorem fits.change (p : fits d x t h y) (u : Agree y r h) : fits d x t h r :=
  fun i l v a z => (u i l).symm.trans (p i l v a z)

theorem fits.transfer (p : fits d x t h y) (u : Agree x r t) : fits d r t h y :=
  fun i l v a z => p i l v a (z.localize (flip u))

theorem fits.weaken (p : fits d x t h y) (u : n ≤ t) : fits d x n h y :=
  fun i l v a z => p i l v a (z.grow u)

theorem fits.forced (p : fits d x t h y) (z : writes d x t h r) : Agree r y h := by
  intro i hi
  have lt : bit r i < S 1 := ltS.mpr ((bit_cases r i).elim
    (fun e => e.symm ▸ zle _) (fun e => .inl e))
  exact (p i hi _ lt (z i hi)).symm

theorem Runs.fits (u : Runs d x y) (t h : N M) : fits d x t h y :=
  fun _ _ _ _ z => z.unique u

/-- The two guesses are quantified over every possible compatible completion
    of the finite forward information. All costs refer to the same deadline. -/
def cert (e d g : N M) (A x : Real M) (k q t : N M) :=
  ∀ v, v < S (lastWord (lo q)) → ∀ s, s < S (lastWord (lo q)) →
    fits d x t (lo q) (sample v) → fits g x t (lo q) (sample s) →
    paid e (join A (sample v)) k q (sample s)

theorem certPC (e d g : N M) (p : Digits B X) (u : Digits B Y)
    (k : Computes (bit B) a) (q : Computes (bit B) b) (t : Computes (bit B) c) :
    Check (bit B) (fun i => cert e d g (X i) (Y i) (a i) (b i) (c i)) := by
  unfold cert
  have bnd := (lastWordPC q.left).succ
  apply checkEvery _ bnd
  apply checkEvery _ (bnd.ap ident.left)
  apply impliesPC (fitsPC d (u.pre ident.left.left) (t.ap ident.left.left)
    (q.left.ap ident.left.left) (Digits.word ident.left.right))
  apply impliesPC (fitsPC g (u.pre ident.left.left) (t.ap ident.left.left)
    (q.left.ap ident.left.left) (Digits.word ident.right))
  exact paidPC e ((p.pre ident.left.left).weave (Digits.word ident.left.right))
    (k.ap ident.left.left) (q.ap ident.left.left) (Digits.word ident.right)

theorem cert_iff : cert e d g A x k q t ↔
    ∀ V s, fits d x t (lo q) V → fits g x t (lo q) s → paid e (join A V) k q s := by
  refine ⟨fun p V s hV hs => ?_,fun u _ _ _ _ => u _ _⟩
  have ub (r : Real M) : Cyl r (lo q) < S (lastWord (lo q)) :=
    ltS.mpr (level_le _ _ ⟨_,rfl⟩)
  have h := p _ (ub V) _ (ub s) (hV.change (sample_agrees _ _)) (hs.change (sample_agrees _ _))
  exact paid_change h (weave (same _ _) (flip (sample_agrees _ _))) (flip (sample_agrees _ _))

theorem cert.sound (p : cert e d g A x k q t) (u : Runs d x V) (v : Runs g x s) :
    paid e (join A V) k q s := cert_iff.mp p _ _ (u.fits _ _) (v.fits _ _)

theorem cert.grow (p : cert e d g A x k q t) (u : t ≤ n) : cert e d g A x k q n :=
  fun i hi j hj a b => p i hi j hj (a.weaken u) (b.weaken u)

theorem cert.localize (p : cert e d g A x k q t) (u : Agree x y t) :
    cert e d g A y k q t :=
  fun i hi j hj a b => p i hi j hj (a.transfer (flip u)) (b.transfer (flip u))

theorem cert.rectangle (p : cert e d g A (input A G r) k q t)
    (u : Agree G x t) (v : Agree r y t) : cert e d g A (input A x y) k q t :=
  p.localize (weave (weave (same _ _) u) v)

theorem cert_complete (u : Runs d x V) (v : Runs g x s) :
    (∃ t, cert e d g A x k q t) ↔ paid e (join A V) k q s := by
  refine ⟨fun ⟨t,p⟩ => p.sound u v,fun h => ?_⟩
  obtain ⟨i,hv⟩ := u.prefix (lo q)
  obtain ⟨j,hs⟩ := v.prefix (lo q)
  refine ⟨plus i j,cert_iff.mpr (fun V' s' a b => ?_)⟩
  exact paid_change h (weave (same _ _) (a.forced (hv.grow (leP _ _))))
    (b.forced (hs.grow (leQ _ _)))

def pieces (e d g : N M) (A G : Real M) (w k q t : N M) (r : Real M) :=
  InCyl r w ∧ cert e d g A (input A G r) k q t

theorem piecesL (e d g : N M) (A G : Real M) (w k q t : N M) :
    Local (plus t (lo w)) (pieces e d g A G w k q t) :=
  fun _ _ a u => ⟨u.1.transfer (a.mono (leQ _ _)),u.2.rectangle (same _ _) (a.mono (leP _ _))⟩

theorem piecesPC (e d g : N M) (p : TLe A B) (u : Digits B X) (w : N M)
    (k : Computes (bit B) a) (q : Computes (bit B) b) (t : Computes (bit B) c)
    (r : Computes (bit B) f) :
    Check (bit B) (fun i => pieces e d g A (X i) w (a i) (b i) (c i) (sample (f i))) :=
  (inCylPC r (kon w)).both (certPC e (d:=d) (g:=g) (Digits.fixed p)
    (((Digits.fixed p).weave u).weave (Digits.word r)) k q t)

theorem piecesR (e d g : N M) (A G : Real M) (w k q t : N M) :
    Region M (pieces e d g A G w k q t) :=
  checked_region (piecesL _ _ _ _ _ _ _ _ _)
    (piecesPC e d g (join_l A G) (Digits.fixed (join_r A G)) w (kon k) (kon q) (kon t) ident)

theorem pieces_change (h : Agree G y t) :
    pieces e d g A G w k q t = pieces e d g A y w k q t := by
  funext z
  apply propext
  exact ⟨fun p => ⟨p.1,p.2.rectangle h (same _ _)⟩,fun p => ⟨p.1,p.2.rectangle (flip h) (same _ _)⟩⟩

theorem pieces_grow (h : t ≤ n) (u : pieces e d g A G w k q t r) : pieces e d g A G w k q n r :=
  ⟨u.1,u.2.grow h⟩

theorem certified_sample (hw : InCyl r w) (u : Runs d (input A G r) V)
    (v : Runs g (input A G r) s) (p : paid e (join A V) k q s) :
    ∃ t, pieces e d g A G w k q t r := by
  obtain ⟨t,ht⟩ := (cert_complete u v).mpr p
  exact ⟨t,hw,ht⟩

end LeastPredecessor.Internal
