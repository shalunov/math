import CohenInternal.Reverse
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open IU823FO.Machine (Smallest)

theorem sample_pairPC (g : Computes (Null M) a) (h : Computes (Null M) b)
    (k : Computes (Null M) c) : Computes (Null M) (fun i =>
      bit (join (sample (a i)) (sample (b i))) (c i)) := by
  let t := (compDiv (Null M)).ap k
  apply (t.right.ifz (samplePC g t.left) (samplePC h t.left)).cong
  intro i
  obtain ⟨j,y|y⟩ := parity (c i)
  · simp only [y,div_even,lo_cp,hi_cp,ite_true];exact (join_spec _ _ j).1.symm
  simp only [y,div_odd,lo_cp,hi_cp,ite_eq_right nz];exact (join_spec _ _ j).2.symm

theorem evidencePC (p : Op M) (g : Computes (Null M) a) (h : Computes (Null M) b)
    (k : Computes (Null M) c) (s : Computes (Null M) d) :
    Check (Null M) (fun i => Evidence p (sample (a i)) (sample (b i)) (c i) (d i)) := by
  let y := (k.pair s.left).pair s.right.left
  let u := p.asks.ap y
  let v := (u.ap ident.left).look ident.right
  let f := fun i => p.need (cp (cp (c i) (lo (d i))) (lo (hi (d i))))
  exact (p.test.pre y).both (checkEvery (T:=fun i j => lo (look (f i) j) < d i ∧
    bit (join (sample (a i)) (sample (b i))) (lo (look (f i) j)) = hi (look (f i) j))
    ((Check.lt v.left (s.ap ident.left)).both
      (Check.eq (sample_pairPC (g.ap ident.left) (h.ap ident.left) v.left) v.right)) u.left)

theorem firstEvidencePC (p : Op M) (g : Computes (Null M) a) (h : Computes (Null M) b)
    (k : Computes (Null M) c) (s : Computes (Null M) d) :
    Check (Null M) (fun i => Smallest (Evidence p (sample (a i)) (sample (b i)) (c i)) (d i)) :=
  (evidencePC p g h k s).both
    (checkEvery (T:=fun i z => ¬Evidence p (sample (a i)) (sample (b i)) (c i) z)
      (evidencePC p (g.ap ident.left) (h.ap ident.left) (k.ap ident.left) ident.right).neg s)

theorem writesPC (p : Op M) (g : Computes (Null M) a) (h : Computes (Null M) b)
    (k : Computes (Null M) c) (s : Computes (Null M) d) :
    Check (Null M) (fun i => Writes p (sample (a i)) (sample (b i)) (c i) (d i)) := by
  let F := fun i j z => Smallest (Evidence p (sample (a i)) (sample (b i)) j) z ∧
    lo z = bool (look (d i) j)
  apply checkEvery (T:=fun i j => ∃ z, z < c i ∧ F i j z) _ s.left
  apply checkSome (T:=fun i => F (lo i) (hi i)) _ (k.ap ident.left)
  exact (firstEvidencePC p (g.ap ident.left.left) (h.ap ident.left.left)
    ident.left.right ident.right).both
      (Check.eq ident.right.left ((s.ap ident.left.left).look ident.left.right).bool)

def ByTime (p : Op M) (t : N M) (B R : Real M) (h : N M) :=
  ∃ w, w < S (lastWord (lo t)) ∧ Level (lo t) w ∧ Mask (hi t) w ∧ Writes p B R h w

theorem byTimePC (p : Op M) (t : Computes (Null M) a) (g : Computes (Null M) b)
    (h : Computes (Null M) c) (k : Computes (Null M) d) :
    Check (Null M) (fun i => ByTime p (a i) (sample (b i)) (sample (c i)) (d i)) := by
  apply checkSome (T:=fun i w => Level (lo (a i)) w ∧ Mask (hi (a i)) w ∧
    Writes p (sample (b i)) (sample (c i)) (d i) w) _ (lastWordPC t.left).succ
  exact (levelPC (t.ap ident.left).left ident.right).both
    ((Listing.maskPC (t.ap ident.left).right ident.right).both
      (writesPC p (g.ap ident.left) (h.ap ident.left) (k.ap ident.left) ident.right))

def ByWord (p : Op M) (t v h w : N M) :=
  Level h w ∧ ByTime p t (sample v) (sample w) h

theorem byWordPC (p : Op M) (t : Computes (Null M) a) (g : Computes (Null M) b)
    (h : Computes (Null M) c) (k : Computes (Null M) d) :
    Check (Null M) (fun i => ByWord p (a i) (b i) (c i) (d i)) :=
  (levelPC h k).both (byTimePC p t g k h)

theorem byWordCountPC (p : Op M) (t : Computes (Null M) a) (g : Computes (Null M) b)
    (h : Computes (Null M) c) :
    Computes (Null M) (fun i => count (ByWord p (a i) (b i) (c i))) :=
  countLevelPC (T:=fun i => ByWord p (a i) (b i) (c i))
    (byWordPC p (t.ap ident.left) (g.ap ident.left) (h.ap ident.left) ident.right) h
    (fun _ _ y => y.1)

def Cheap (p : Op M) (j t u v h : N M) :=
  stretch (count (ByWord p t v h)) (plus (S j) (S u)) < pow h

theorem cheapPC (p : Op M) {f : Fn M} (j : Computes (Null M) a) (t : Computes (Null M) b)
    (u : Computes (Null M) c) (v : Computes (Null M) d) (h : Computes (Null M) f) :
    Check (Null M) (fun i => Cheap p (a i) (b i) (c i) (d i) (f i)) :=
  Check.lt (shiftPC (byWordCountPC p t v h) (j.succ.add u.succ)) (shiftPC (kon 1) h)

end CohenWords.Internal
