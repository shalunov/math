import CohenInternal.Stability
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def smallStep (e d : N M) (V B G : Real M) (l k j t h : N M) :=
  stretch (stretch (size (both e d V B G k j t) t) l) h ≤ stretch (size (trial e V B k h) h) t

def tailSmall (e d : N M) (V B G : Real M) (l j m : N M) :=
  ∀ k, m ≤ k → small e d V B G l k j

theorem tailSmall_iff (e d : N M) (V B G : Real M) (l j m : N M) :
    tailSmall e d V B G l j m ↔
    ∀ p, ∃ h, smallStep e d V B G l (plus m (lo p)) j (hi p) h := by
  refine ⟨fun a p => a _ (leP _ _) _,?_⟩
  intro r k km t
  obtain ⟨q,rfl⟩ := apart km
  simpa only [lo_cp,hi_cp,smallStep] using r (cp q t)

theorem low_iff (e d : N M) (V B G : Real M) (l j : N M) :
    low e d V B G l j ↔
    ∃ m, ∀ p, ∃ h, smallStep e d V B G l (plus m (lo p)) j (hi p) h :=
  exists_congr (tailSmall_iff _ _ _ _ _ _ _)

theorem smallStepD (e d : N M) (V G : Real M) (l j : N M) (b : RV C X)
    (k : Num C K₀) (t : Num C T) (h : Num C H) :
    D C (fun i => smallStep e d V (X i) G l (K₀ i) j (T i) (H i)) :=
  (stretchD (stretchD (bothSizeD _ _ _ _ _ b k t) (Num.const _)) h).le
    (stretchD (trialSizeD (Num.const _) (RV.const _) b k h) t)

theorem lowD (e d : N M) (V G : Real M) (l j : N M) (b : RV C X) :
    D C (fun i => low e d V (X i) G l j) := by
  apply D.congr _ fun _ => (low_iff _ _ _ _ _ _ _).symm
  apply D.exN
  apply D.allN
  apply D.exN
  let m := (Num.norm (IU823FO.V.last C)).up.up
  let p := (Num.norm (IU823FO.V.last C.up)).up
  exact smallStepD _ _ _ _ _ _ b.up.up.up (m.add p.lo) p.hi (Num.norm (IU823FO.V.last _))

theorem small.change (a : small e d V B G l k j) (u : Agree G y j) :
    small e d V B y l k j := by
  intro t
  obtain ⟨h,q⟩ := a t
  have b := size_mono (bothR e d V B y k j t) (bothR e d V B G k j t) t
    (fun _ r => ⟨r.1,writes.change r.2 (flip u)⟩)
  exact ⟨h,ll (stretch_mono _ (stretch_mono _ b)) q⟩

theorem small.base (a : small e d V B G l k j) (u : Agree B y k) :
    small e d V y G l k j := by
  intro t
  obtain ⟨h,q⟩ := a t
  have b := size_mono (bothR e d V y G k j t) (bothR e d V B G k j t) t
    (fun _ r => ⟨writes.change r.1 (flip u),r.2⟩)
  have z := size_mono (trialR e V B k h) (trialR e V y k h) h
    (fun _ r => writes.change r u)
  exact ⟨h,ll (ll (stretch_mono _ (stretch_mono _ b)) q) (stretch_mono _ z)⟩

theorem small.longer (a : small e d V B G l k j) (u : j ≤ m) :
    small e d V B G l k m := by
  intro t
  obtain ⟨h,q⟩ := a t
  have b := size_mono (bothR e d V B G k m t) (bothR e d V B G k j t) t
    (fun _ r => ⟨r.1,fun i h => r.2 i (tll h u)⟩)
  exact ⟨h,ll (stretch_mono _ (stretch_mono _ b)) q⟩

theorem low.change (a : low e d V B G l j) (u : Agree G y j) : low e d V B y l j := by
  obtain ⟨m,b⟩ := a
  exact ⟨m,fun k h => (b k h).change u⟩

section
variable {X Y Z : N M → Real M} {α β γ δ ε : Fn M}

theorem smallStepPC (e d : N M) (x : Digits A X) (y : Digits A Y) (z : Digits A Z)
    (l : Computes (bit A) α) (k : Computes (bit A) β) (j : Computes (bit A) γ)
    (t : Computes (bit A) δ) (h : Computes (bit A) ε) :
    Check (bit A) (fun i => smallStep e d (X i) (Y i) (Z i) (α i) (β i) (γ i) (δ i) (ε i)) :=
  Check.le (shiftPC (shiftPC (bothCount e d x y z k j t) l) h) (shiftPC (trialCount e x y k h) t)

theorem tailSmallPC (e d : N M) (x : Digits A X) (y : Digits A Y) (z : Digits A Z)
    (l : Computes (bit A) α) (j : Computes (bit A) β) (m : Computes (bit A) γ) :
    Check (bit (jump (jump A))) (fun i => tailSmall e d (X i) (Y i) (Z i) (α i) (β i) (γ i)) := by
  let F (i p h : N M) := smallStep e d (X i) (Y i) (Z i) (α i)
    (plus (γ i) (lo p)) (β i) (hi p) h
  have r := two_queries (A:=A) (F:=F)
    (smallStepPC e d (x.pre ident.left.left) (y.pre ident.left.left) (z.pre ident.left.left)
      (l.ap ident.left.left) ((m.ap ident.left.left).add ident.left.right.left)
      (j.ap ident.left.left) ident.left.right.right ident.right)
  exact r.congr fun _ => (tailSmall_iff _ _ _ _ _ _ _ _).symm

end

end CohenInternal
