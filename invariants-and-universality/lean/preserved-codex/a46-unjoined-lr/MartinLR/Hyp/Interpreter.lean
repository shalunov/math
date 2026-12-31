import MartinLR.Hyp.Portable
import MartinLR.Hyp.Bound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

open RR.Internal.Listing IU8114.Finite Computes
variable {o : Real M}

def cert (i : N M) := HaltCert (sample (lo i)) (lo (hi i)) (hi (hi i))
theorem certPC (y : Real M) : Check (bit y) cert :=
  Computes.trans (RR.Internal.Consumer.null_le y)
    ((sampleVerified ident.left ident.right.right.left).both
      (rowPC ident.right.right.left ident.right.left.left
        (ident.right.left.right.pair ident.right.right.right) (kon 0)))

theorem sample_correct (v : Real M) (i t : N M) :
    HaltCert (sample (Cyl v (lo (lo t)))) i t ↔ HaltCert v i t := by
  have a : Agree (sample (Cyl v (lo (lo t)))) v (lo (lo t)) := by
    intro j l
    rw [sample_bit,Cyl,look_tab (bitIn v) l,bit_bool]
  exact and_congr (Iff.intro (verified_local a)
    (verified_local (fun j h => (a j h).symm))) Iff.rfl

/-- Compile a jump query with a parameter. Correctness at one parameter
uses only the oracle simulation there, even when other parameters are junk. -/
theorem compiler {G : Real M → Fn M} (h : Portable.U y G) :
    ∃ e, ∀ (z : Real M) (p : N M) (v : Real M), (∀ k, G z (cp p k) = bit v k) →
      ∀ i, bit (jump (join y z)) (cp e (cp p i)) = bit (jump v) i := by
  let W := fun z (a : N M) => IU823FO.tab (lo (lo (hi a))) (fun j => G z (cp (lo (lo a)) j))
  have w : Portable.U y W := by
    apply Portable.U.tab (r:=fun z a j => G z (cp (lo (lo a)) j)) ident.right.left.left
    exact h.ap (Portable.fixed (ident.left.left.left.pair ident.right))
  obtain ⟨e,d⟩ := ((Portable.fixed (show Computes (bit y) _ from certPC y)).ap
    (w.pair (Portable.fixed (ident.left.right.pair ident.right)))).2
  refine ⟨e,fun z p v q i => ?_⟩
  have test (t) : Out (join y z) e (cp (cp p i) t) 0 ↔ HaltCert v i t := by
    have eq : (fun j => G z (cp p j)) = bit v := funext q
    rw [d]
    simp only [W,lo_cp,hi_cp,eq,zero_test,cert]
    exact sample_correct v i t
  apply same_bit
  rw [jump_spec,jump_spec]
  constructor
  · rintro ⟨t,a,b⟩
    rw [lo_cp,hi_cp] at b
    exact ⟨hi t,(test _).mp ⟨_,a,b⟩⟩
  rintro ⟨t,a⟩
  obtain ⟨u,b,c⟩ := (test t).mpr a
  exact ⟨cp u t,by simp only [HaltCert,lo_cp,hi_cp];exact ⟨b,c⟩⟩

/-- State is the target row address. A child address is computed from
the parent and the original predecessor, with no search for embeddings. -/
def parameter (e w i : N M) := cp e (cp w i)
def query (e w i n : N M) := cp e (cp (parameter e w i) n)
def child (δ : Fn M) (p k : N M) := δ (cp (lo (hi p)) (lo k))
def address (δ : Fn M) (p k : N M) :=
  cp (child δ p k) (query (lo p) (child δ p k) (lo k) (hi k))

def flag (o : Real M) (a : N M) :=
  let d := div2 (hi a)
  if hi d = 0 then 0 else bit o (cp (S (lo (lo d))) (hi (hi (lo a))))
def direct (x : Real M) (a : N M) :=
  let d := div2 (hi a)
  if hi d = 0 then bit x (lo d) else 0
def simulate (x o : Real M) (δ : Fn M) (z : Real M) (a : N M) :=
  if flag o a = 0 then direct x a else bit z (address δ (lo a) (lo (div2 (hi a))))

theorem queryPC {a b c d : Fn M} (p : Computes s a) (q : Computes s b)
    (r : Computes s c) (u : Computes s d) :
    Computes s (fun i => query (a i) (b i) (c i) (d i)) :=
  p.pair ((p.pair (q.pair r)).pair u)

theorem simulateU (a : TLe x y) (b : TLe o y) (c : Computes (bit y) f) :
    Portable.U y (simulate x o f) := by
  have d := (compDiv (bit y)).ap ident.right
  have p := c.ap (ident.left.right.left.pair d.left.left)
  apply Portable.read
  · exact d.right.ifz (kon 0) (Computes.ap b (d.left.left.succ.pair ident.left.right.right))
  · exact d.right.ifz (Computes.ap a d.left) (kon 0)
  exact p.pair (queryPC ident.left.left p d.left.left d.left.right)

theorem read_even (x o : Real M) (f : Fn M) (z : Real M) (e w i n : N M) :
    simulate x o f z (cp (parameter e w i) (ev n)) = bit x n := by
  simp only [simulate,flag,direct,lo_cp,hi_cp,div_even,ite_true]

theorem read_odd (x o : Real M) (f : Fn M) (z : Real M) (e w i n : N M) :
    simulate x o f z (cp (parameter e w i) (S (ev n))) = 1 ↔
      Lt o (lo n) i ∧ bit z (cp (f (cp w (lo n))) (query e (f (cp w (lo n))) (lo n) (hi n))) = 1 := by
  simp only [simulate,flag,direct,lo_cp,hi_cp,div_odd,ite_eq_right nz,parameter,
    address,child,Lt]
  have h : bit o (cp (S (lo n)) i) = 0 ∨ bit o (cp (S (lo n)) i) = 1 := by
    unfold bit; split <;> simp
  rcases h with h|h <;> simp [h,Ne.symm nz,nz]

end MartinLR.Hyp
