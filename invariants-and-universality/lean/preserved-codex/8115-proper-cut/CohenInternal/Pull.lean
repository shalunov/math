import CohenInternal.Avoid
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

theorem runs_from_prefixes (a : ∀ i, ∃ h B, writes e x h (S i) B) :
    ∃ B, Runs e x B := by
  let T (i p : N M) := out e x (lo p) i (bit (sample (hi p)) i)
  have pc : Check (bit x) (fun j => T (lo j) (hi j)) :=
    outPC e (Digits.fixed (TLe.refl x)) ident.right.left ident.left
      (samplePC ident.right.right ident.left)
  have b (i) : ∃ p, T i p := by
    obtain ⟨h,B,w⟩ := a i
    exact ⟨cp h (Cyl B (S i)),by
      simp only [T,lo_cp,hi_cp]
      rw [← sample_agrees B (S i) i (next _)]
      exact w i (next _)⟩
  obtain ⟨f,q,g⟩ := choose_check (P:=T) pc b
  let r (i) := bit (sample (hi (f i))) i
  have z : Computes (bit x) r := samplePC q.right ident
  refine ⟨tape r,?_⟩
  intro i y
  have u : Out x e i (r i) := by
    obtain ⟨t,_,v,w⟩ := g i
    exact ⟨t,v,w⟩
  rw [z.1.bit_tape,show bool (r i) = r i from bit_bool _ _]
  exact ⟨fun w => out_deterministic u w,fun h => h ▸ u⟩

theorem trial_ext (e : N M) (V : Real M) (t : N M) (g : Agree B y k) :
    trial e V B k t = trial e V y k t := by
  funext z
  exact propext ⟨fun u => writes.change u g,fun u => writes.change u (flip g)⟩

theorem smallStep_ext (e d : N M) (V G : Real M) (l j t h : N M) (g : Agree B y k) :
    smallStep e d V B G l k j t h ↔ smallStep e d V y G l k j t h := by
  unfold smallStep both
  rw [trial_ext e V t g,trial_ext e V h g]

def picked (P : N M → N M → Real M → Prop) (n : N M) (B : Real M) (w : N M) :=
  ∃ a, ∀ r, ∃ t, P (cp n (cp w (cp a r))) t B

def record (e d : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (m h p : N M) (z : Real M) :=
  let n := lo m
  let i := lo (hi m)
  let r := hi (hi m)
  let w := lo i
  let a := lo (hi i)
  let b := hi (hi i)
  let Y := sample (lo p)
  let k := lo (lo p)
  let t := lo (hi p)
  S r ≤ k ∧ t ≤ k ∧ plus b (lo r) ≤ k ∧ trial e V Y k h z ∧
    trial d V (sample w) (lo w) h z ∧ P (cp n (cp w (cp a r))) t Y ∧
    smallStep e d V Y (sample w) (S (rankCost n)) (plus b (lo r)) (lo w) (hi r) (hi (hi p))

def pull (e d : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (m h : N M) (z : Real M) := ∃ p, p < h ∧ record e d V P m h p z

theorem recordPC (u : Stages V P) (e d : N M)
    (m : Computes (bit V) a) (h : Computes (bit V) b)
    (p : Computes (bit V) c) (z : Computes (bit V) f) :
    Check (bit V) (fun i => record e d V P (a i) (b i) (c i) (sample (f i))) := by
  have X := Digits.fixed (TLe.refl V)
  have W := m.right.left.left
  have r := m.right.right
  have L := (m.left.left.add m.left.right.succ).succ
  have t := p.right.left
  have k := p.left.left
  have K := m.right.left.right.right.add r.left
  have v := X.weave (Digits.word z)
  have g := m.left.pair (W.pair (m.right.left.right.left.pair r))
  exact (Check.le r.succ k).both ((Check.le t k).both ((Check.le K k).both
    ((writesPC e v h k (Digits.word p.left)).both
      ((writesPC d v h W.left (Digits.word W)).both ((u.check g t p.left).both
        (smallStepPC e d X (Digits.word p.left) (Digits.word W) L K W.left r.right p.right.right))))))

theorem pull_stages (u : Stages V P) (e d : N M) : Stages V (pull e d V P) := by
  constructor
  · rintro m t x y g ⟨p,r,a,b,c,w,q,j,k⟩
    exact ⟨p,r,a,b,c,trialL _ _ _ _ _ _ _ g w,trialL _ _ _ _ _ _ _ g q,j,k⟩
  · rintro m t h g x ⟨p,r,a,b,c,w,q,j,k⟩
    exact ⟨p,tll r g,a,b,c,writes.grow w g,writes.grow q g,j,k⟩
  unfold pull
  apply checkSome _ ident.right.left
  exact recordPC u _ _ ident.left.left ident.left.right.left ident.right ident.left.right.right

theorem pull_output (a : accepted (pull e d V P) n i s) :
    ∃ B, Runs e (join V s) B := by
  apply runs_from_prefixes
  intro r
  obtain ⟨h,p,_,g⟩ := a r
  simp only [record,lo_cp,hi_cp] at g
  exact ⟨h,sample (lo p),fun x q => g.2.2.2.1 x (tll q g.1)⟩

end CohenInternal
