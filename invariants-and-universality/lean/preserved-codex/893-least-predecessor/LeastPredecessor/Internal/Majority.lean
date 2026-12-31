import LeastPredecessor.Internal.Deterministic
import RR.ModelReady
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

variable {e u p : N M} {X : N M → Real M}

def trial (e : N M) (B G : Real M) (k h : N M) (z : Real M) :=
  writes e (join B z) h k G

def reaches (e : N M) (B G : Real M) (l p k h : N M) :=
  stretch p h ≤ stretch (size (trial e B G k h) h) l

def persistent (e : N M) (B G : Real M) (l p : N M) :=
  ∀ k, ∃ h, reaches e B G l p k h

theorem trialL (e : N M) (B G : Real M) (k h : N M) :
    Local h (trial e B G k h) :=
  fun _ _ j u => writes.localize u (weave (same _ _) j)

theorem trialR (e : N M) (B G : Real M) (k h : N M) :
    Region M (trial e B G k h) :=
  checked_region (trialL _ _ _ _ _)
    (writesPC e ((Digits.fixed (join_l B G)).weave (Digits.word ident))
      (kon h) (kon k) (Digits.fixed (join_r B G)))

theorem reachesPC (e : N M) (l : N M) (u : TLe A B) (v : Digits B X)
    (p : Computes (bit B) a) (k : Computes (bit B) b) (h : Computes (bit B) c) :
    Check (bit B) (fun i => reaches e A (X i) l (a i) (b i) (c i)) := by
  have z := sizePC (P:=fun i => trial e A (X i) (b i) (c i)) h (fun _ => trialL _ _ _ _ _)
    (writesPC e ((Digits.fixed u).weave (Digits.word ident.right))
      (h.ap ident.left) (k.ap ident.left) (v.pre ident.left))
  exact Check.le (shiftPC p h) (shiftPC z (kon l))

theorem persistentD (e : N M) (B G : Real M) (l : N M) : LocalPred M (persistent e B G l) := by
  have d := reachesPC e l (join_l B G) (Digits.fixed (join_r B G))
    ident.left ident.right.left ident.right.right
  intro Γ A i a
  apply D.allN
  apply D.exN
  exact (d.localPred (a.up.up.cp ((Num.norm (IU823FO.V.last A)).up.cp
    (Num.norm (IU823FO.V.last _))))).congr fun _ => by simp only [lo_cp,hi_cp]

theorem reaches.bound (u : reaches e B G l p k h) : p ≤ pow l := by
  have a := ll u (stretch_mono l (size_le (trialR _ _ _ _ _) _))
  rw [scaled_pow] at a
  exact cancel_stretch a

theorem reaches.grow (u : reaches e B G l p k h) (v : h ≤ n) :
    reaches e B G l p k n := by
  obtain ⟨t,rfl⟩ := apart v
  have a := size_mono (trialR e B G k h) (trialR e B G k (plus h t)) (plus h t)
    (fun _ r => writes.grow r v)
  rw [size_scale (trialR _ _ _ _ _) (trialL _ _ _ _ _)] at a
  have b := stretch_mono t u
  rw [stretch_swap (size _ _)] at b
  unfold reaches
  rw [stretch_assoc]
  exact ll b (stretch_mono _ a)

theorem reaches.change (u : reaches e B G l p k h) (g : Agree G y k) :
    reaches e B y l p k h :=
  ll u (stretch_mono _ (size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) _
    (fun _ w => writes.change w g)))

theorem pin (u : persistent e B G l 1) :
    ∃ p m, 1 ≤ p ∧ persistent e B G l p ∧ ∀ h, ¬ reaches e B G l (S p) m h := by
  have zero : persistent e B G l 0 := by
    intro k
    exact ⟨0,by unfold reaches;rw [zero_stretch];exact zle _⟩
  have bnd : Bounded (persistent e B G l) := by
    refine ⟨S (pow l),fun p v => ?_⟩
    obtain ⟨_,h⟩ := v 0
    exact ltS.mpr h.bound
  obtain ⟨p,hp,h⟩ := max_index (persistentD e B G l) zero bnd
  have g : 1 ≤ p := by
    rcases casesN p with rfl|⟨p,rfl⟩
    · exact (h u).elim
    exact Sle.mpr (ltS.mpr (zle _))
  apply Classical.byContradiction
  intro hn
  apply h
  intro m
  apply Classical.byContradiction
  intro hm
  exact hn ⟨p,m,g,hp,fun t r => hm ⟨t,r⟩⟩

/-- Both proposed words extend the same pinned prefix. At a common deadline
    two different proposals would exceed its strict upper bound. -/
theorem unique_guess (pos : 1 ≤ p) (cap : ∀ t, ¬reaches e B G l (S p) m t)
    (extn : m ≤ k) (agree : Agree y G m)
    (a : reaches e B y l p k h) (b : reaches e B G l p k t) : Agree y G k := by
  apply Classical.byContradiction
  intro hn
  let H := plus h t
  let P := trial e B y k H
  let Q := trial e B G k H
  let U (z : Real M) := P z ∨ Q z
  have pr : Region M P := trialR _ _ _ _ _
  have qr : Region M Q := trialR _ _ _ _ _
  have ur : Region M U := fun z => (pr z).or (qr z)
  have dis (z) (r : P z) (s : Q z) : False :=
    hn (fun i hi => out_definite (r i hi) (s i hi))
  have eq : size U H = plus (size P H) (size Q H) :=
    size_add pr qr (trialL _ _ _ _ _) dis (fun _ => Iff.rfl)
  have sub : size U H ≤ size (trial e B G m H) H := by
    apply size_mono ur (trialR _ _ _ _ _)
    rintro z (r|s)
    · exact writes.change (k:=m) (fun i hi => r i (tll hi extn)) agree
    exact fun i hi => s i (tll hi extn)
  apply cap H
  have le : S p ≤ plus p p := by
    have f := monoR p pos
    rw [show (1:N M) = S 0 from rfl,ps,p0] at f
    exact f
  apply ll (stretch_mono H le)
  apply ll _ (stretch_mono l sub)
  rw [eq,stretch_add,stretch_add]
  exact sum_mono (a.grow (leP _ _)) (b.grow (leQ _ _))

def guess (e : N M) (B : Real M) (l p w i v : N M) :=
  InCyl (sample (lo v)) w ∧ reaches e B (sample (lo v)) l p (plus (lo w) (S i)) (hi v)

theorem guessPC (e : N M) (B : Real M) (l p w : N M) :
    Check (bit B) (fun z => guess e B l p w (lo z) (hi z)) :=
  (inCylPC ident.right.left (kon w)).both
    (reachesPC e l (TLe.refl B) (Digits.word ident.right.left) (kon p)
      ((kon (lo w)).add ident.left.succ) ident.right.right)

theorem majority_reduction (u : persistent e B G l 1) : TLe G B := by
  obtain ⟨p,m,pos,hp,cap⟩ := pin u
  have all (i : N M) : ∃ v, guess e B l p (Cyl G m) i v := by
    let k := plus m (S i)
    obtain ⟨h,a⟩ := hp k
    refine ⟨cp (Cyl G k) h,?_⟩
    simp only [guess,lo_cp,hi_cp,Cyl,lo_tab]
    have j : lo (Cyl G m) ≤ k := by rw [Cyl,lo_tab];exact leP _ _
    exact ⟨(own G m).transfer ((sample_agrees G k).mono j),a.change (sample_agrees G k)⟩
  obtain ⟨f,hf,hg⟩ := choose_check (P:=guess e B l p (Cyl G m)) (guessPC _ _ _ _ _) all
  apply (samplePC hf.left ident).cong
  intro i
  obtain ⟨a,b⟩ := hg i
  rw [show lo (Cyl G m) = m from lo_tab _ _] at b
  obtain ⟨_,z⟩ := hp (plus m (S i))
  exact unique_guess pos cap (leP _ _) (flip (agreeCyl a)) b z i (tll (next _) (leQ _ _))

end LeastPredecessor.Internal
