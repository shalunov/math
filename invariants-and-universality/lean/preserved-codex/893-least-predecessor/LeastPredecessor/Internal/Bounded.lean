import FirstJump.Minima.Internal.Random
import RR.ModelSigma
import RR.ModelStage
import RR.ModelVerify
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

/-- All indices, including the indices of possibly partial programs, are internal. -/
def Runs (c : N M) (x y : Real M) := Implements x c (bit y)

theorem program_of_le (h : TLe y x) : ∃ c, Runs c x y := compile h

def Digits (B : Real M) (X : N M → Real M) :=
  Computes (bit B) (fun i => bit (X (lo i)) (hi i))

variable {X Y : N M → Real M}

theorem Digits.get (h : Digits B X) (u : Computes (bit B) a) (z : Computes (bit B) b) :
    Computes (bit B) (fun i => bit (X (a i)) (b i)) := by
  simpa only [lo_cp,hi_cp] using Computes.ap h (u.pair z)

theorem Digits.fixed (h : TLe A B) : Digits B (fun _ => A) :=
  Computes.ap h ident.right

theorem Digits.word (h : Computes (bit B) a) : Digits B (fun i => sample (a i)) :=
  samplePC (h.ap ident.left) ident.right

theorem Digits.pre (h : Digits B X) (u : Computes (bit B) a) :
    Digits B (fun i => X (a i)) := h.get (u.ap ident.left) ident.right

theorem Digits.tab (h : Digits B X) (u : Computes (bit B) a) :
    Computes (bit B) (fun i => Cyl (X i) (a i)) :=
  Computes.tab (r:=fun i => bit (X i)) u h

theorem Digits.weave (u : Digits B X) (v : Digits B Y) :
    Digits B (fun i => join (X i) (Y i)) := by
  have p := (compDiv (bit B)).ap ident.right
  apply (p.right.ifz (u.get ident.left p.left) (v.get ident.left p.left)).cong
  intro i
  rcases parity (hi i) with ⟨j,h|h⟩
  · simp only [h,div_even,lo_cp,hi_cp,ite_true];exact (join_spec _ _ _).1.symm
  simp only [h,div_odd,lo_cp,hi_cp,ite_eq_right nz];exact (join_spec _ _ _).2.symm

theorem same (x : Real M) (n : N M) : Agree x x n := fun _ _ => rfl
theorem flip (h : Agree x y n) : Agree y x n := fun i p => (h i p).symm
theorem chain (h : Agree x y n) (g : Agree y r n) : Agree x r n :=
  fun i p => (h i p).trans (g i p)

theorem weave (u : Agree x y n) (v : Agree r s n) : Agree (join x r) (join y s) n := by
  intro j h
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec x r i).1.trans (u i (llt (leP _ _) h))).trans (join_spec y s i).1.symm
  exact ((join_spec x r i).2.trans (v i (llt (leP _ _) (trans (next _) h)))).trans
    (join_spec y s i).2.symm

theorem agreePC (u : Digits B X) (v : Digits B Y) (g : Computes (bit B) a) :
    Check (bit B) (fun i => Agree (X i) (Y i) (a i)) :=
  checkEvery (T:=fun i j => bit (X i) j = bit (Y i) j)
    (Check.eq (u.get ident.left ident.right) (v.get ident.left ident.right)) g

theorem varyingRule (u : Digits B X) (t : Computes (bit B) a)
    (e : Computes (bit B) b) (j : Computes (bit B) c) (r : Computes (bit B) f) :
    Check (bit B) (fun i => Rule (X i) (a i) (b i) (c i) (f i)) := by
  apply Check.congr (selectPC (Check.eq e.left (kon 0)) (Check.eq r (u.get ident j))
    (rulePC t e j r))
  intro i
  by_cases h : lo (b i) = 0 <;> simp only [Rule,h,ite_true,ite_false]

theorem varyingVerified (u : Digits B X) (t : Computes (bit B) a) :
    Check (bit B) (fun i => Verified (X i) (a i)) := by
  apply Check.congr (P:=fun z => ∀ j, j < lo (a z) → ∀ i, i < lo (a z) →
    ∀ y, y < lo (a z) → Row (a z) j i y → Rule (X z) (a z) j i y)
  · apply checkEvery _ t.left
    apply checkEvery _ (t.ap ident.left).left
    apply checkEvery _ (t.ap ident.left.left).left
    have p := t.ap ident.left.left.left
    exact impliesPC (rowPC p ident.left.left.right ident.left.right ident.right)
      (varyingRule (u.pre ident.left.left.left) p ident.left.left.right ident.left.right ident.right)
  exact fun _ => ⟨fun h e i y p => h e (range_row p).1 i (range_row p).2.1 y
    (range_row p).2.2 p,fun h e _ i _ y _ => h e i y⟩

def out (c : N M) (x : Real M) (h i v : N M) :=
  ∃ t, t < h ∧ Verified x t ∧ Row t c i v

def writes (c : N M) (x : Real M) (h k : N M) (y : Real M) :=
  ∀ i, i < k → out c x h i (bit y i)

theorem outPC (e : N M) (u : Digits B X) (t : Computes (bit B) a)
    (j : Computes (bit B) b) (r : Computes (bit B) f) :
    Check (bit B) (fun i => out e (X i) (a i) (b i) (f i)) := by
  unfold out
  apply checkSome _ t
  exact (varyingVerified (u.pre ident.left) ident.right).both
    (rowPC ident.right (kon e) (j.ap ident.left) (r.ap ident.left))

theorem writesPC (e : N M) (u : Digits B X) (t : Computes (bit B) a)
    (k : Computes (bit B) b) (v : Digits B Y) :
    Check (bit B) (fun i => writes e (X i) (a i) (b i) (Y i)) := by
  unfold writes
  apply checkEvery _ k
  exact outPC e (u.pre ident.left) (t.ap ident.left) ident.right (v.get ident.left ident.right)

variable {e : N M}

theorem out.localize (u : out e x h i v) (g : Agree x y h) : out e y h i v := by
  obtain ⟨t,ht,hv,p⟩ := u
  exact ⟨t,ht,Listing.verified_local (g.mono (ll (lo_le _) (.inr ht))) hv,p⟩

theorem out.grow (u : out e x h i v) (l : h ≤ t) : out e x t i v := by
  obtain ⟨j,p,v⟩ := u
  exact ⟨j,tll p l,v⟩

theorem out.unique (u : out e x h i v) (hu : Runs e x r) : bit r i = v := by
  obtain ⟨_,_,hv,p⟩ := u
  exact Implements.read hu hv p

theorem writes.localize (u : writes e x h k r) (g : Agree x y h) :
    writes e y h k r := fun i p => (u i p).localize g

theorem writes.grow (u : writes e x h k r) (l : h ≤ t) :
    writes e x t k r := fun i p => (u i p).grow l

theorem writes.change (u : writes e x h k r) (g : Agree r s k) :
    writes e x h k s := fun i p => g i p ▸ u i p

theorem writes.unique (u : writes e x h k r) (g : Runs e x y) :
    Agree y r k := fun i p => (u i p).unique g

theorem Runs.prefix (hu : Runs e x y) (k : N M) : ∃ h, writes e x h k y := by
  have chk := writesPC e (Digits.fixed (join_l x y)) ident.right ident.left
    (Digits.fixed (join_r x y))
  apply D.ind (r:=fun k => ∃ h, writes e x h k y) _ _ _ k
  · apply D.exN
    exact (chk.localPred ((Num.norm (IU823FO.V.root M)).up.cp
      (Num.norm (IU823FO.V.last _)))).congr fun _ => by rw [lo_cp,hi_cp]
  · exact ⟨0,fun _ p => (lt0 _ p).elim⟩
  intro i ih
  obtain ⟨j,hj⟩ := ih
  obtain ⟨t,hv,hr⟩ := Implements.gives hu i
  refine ⟨plus j (S t),fun l p => ?_⟩
  rcases ltS.mp p with rfl|q
  · exact ⟨t,tll (next _) (leQ _ _),hv,hr⟩
  exact (hj _ q).grow (leP _ _)

end LeastPredecessor.Internal
