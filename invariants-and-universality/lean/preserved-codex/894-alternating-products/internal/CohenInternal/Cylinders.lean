import CohenInternal.Avoidance
import RR.ModelVote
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

def QueryAt (X : Real M) (w u : N M) :=
  (hi (div2 (lo u)) = 0 ∧ bit X (cp (lo (div2 (lo u))) (hi u)) = 1) ∨
  (hi (div2 (lo u)) ≠ 0 ∧ bit (sample w) (lo (div2 (lo u))) = hi u)

theorem queryAt_iff (B : Real M) (w u : N M) :
    QueryAt (graph B) w u ↔ bit (join B (sample w)) (lo u) = hi u := by
  unfold QueryAt
  obtain ⟨j,h|h⟩ := parity (lo u)
  · rw [h,div_even,lo_cp,hi_cp,graph_pair,ev,(join_spec _ _ _).1]
    simp
  rw [h,div_odd,lo_cp,hi_cp,ev,(join_spec _ _ _).2]
  simp only [nz,false_and,false_or]
  exact ⟨And.right,fun v => ⟨nz,v⟩⟩

theorem queryAt_test (g : Computes (Null M) a) (h : Computes (Null M) b) :
    Test (fun i x => QueryAt x (a i) (b i)) := by
  have v := (compDiv (Null M)).ap h.left
  let k := Check.eq v.right (kon 0)
  exact ((test_check k).both (test_bit (v.left.pair h.right))).either
    (test_check (k.neg.both (Check.eq (samplePC g v.left) h.right)))

def Detect (p : Op M) (i w : N M) (X : Real M) :=
  ∃ t, p.live (cp i t) ∧ ∀ j, j < lo (p.need (cp i t)) →
    lo (look (p.need (cp i t)) j) < lo w ∧ QueryAt X w (look (p.need (cp i t)) j)

theorem detect_iff (p : Op M) (i w : N M) (X : Real M) :
    Detect p i w (graph X) ↔ ∃ t, Cert X p i t w := by
  simp only [Detect,Cert,queryAt_iff]

theorem detect_test (p : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b) :
    Test (fun i x => Detect p (a i) (b i) x) := by
  let h := (f.ap ident.left).pair ident.right
  let u := p.asks.ap h
  let v := (u.ap ident.left).look ident.right
  apply Test.ex (F:=fun i t X => p.live (cp (a i) t) ∧ ∀ j, j < lo (p.need (cp (a i) t)) →
    lo (look (p.need (cp (a i) t)) j) < lo (b i) ∧
      QueryAt X (b i) (look (p.need (cp (a i) t)) j))
  apply Test.both (test_check (p.test.pre h))
  apply Test.every (F:=fun z j X =>
    lo (look (p.need (cp (a (lo z)) (hi z))) j) < lo (b (lo z)) ∧
    QueryAt X (b (lo z)) (look (p.need (cp (a (lo z)) (hi z))) j)) _ u.left
  exact (test_check (Check.lt v.left (g.ap ident.left.left).left)).both
    (queryAt_test (g.ap ident.left.left) v)

def Child (p : Op M) (i u d w : N M) (X : Real M) :=
  Level d w ∧ InCyl (sample w) u ∧ Detect p i w X

theorem child_test (p : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b)
    (h : Computes (Null M) c) (k : Computes (Null M) d) :
    Test (fun i x => Child p (a i) (b i) (c i) (d i) x) :=
  (test_check (levelPC h k)).both ((test_check (inCylPC k g)).both (detect_test p f k))

end CohenWords.Internal
