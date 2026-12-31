import MartinLR.Transfer.Product

/-! Compact forcing through the binary graph and the resulting
uniform relative change-of-measure bound. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open Counting RR.Internal.Cubical
open RR.Internal.Listing.Lottery (lane laneD)
open RR.Internal.Listing.Lottery.Shift (lane_agree whole)
open FirstJump.Minima.Internal
namespace Affine
variable {P Q : Real M → Prop} {n m i j : N M} {x y r : Real M}
  {W : N M → Real M} {k : Fn M} {X Y : Γ → Real M} {I J : Γ → N M}

def StreamDef (W : N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M}, Num A I → RV A (fun z => W (I z))

theorem streamD (u : Inside k) (r : Real M) : StreamDef (stream k r) := by
  intro Γ A I i
  exact FnV.tape (t:=fun z b => bit r (k (S (cp (I z) b))))
    (bitD (RV.const _) ((FnV.fixed u).call (i.up.cp (Num.norm (V.last A))).s))

def PairOK (W : N M → Real M) (x y : Real M) (i j : N M) :=
  Bracket (factor i) (rank (W i) j) (rank (lane i x) j) (rank (lane i y) j)
def CheckAt (W : N M → Real M) (P Q : Real M → Prop) (n m : N M) (z : Real M) :=
  ev n ≤ m ∧ (Q (oddPart z) → P (evenPart z) ∨
    ∃ i j, ev (cp i j) < m ∧ ¬PairOK W (evenPart z) (oddPart z) i j)

theorem okD (w : StreamDef W) (x : RV A X) (y : RV A Y) (i : Num A I) (j : Num A J) :
    D A (fun z => PairOK W (X z) (Y z) (I z) (J z)) :=
  bracketD (stretchD (Num.const _) i.s.s) (rankD (w i) j)
    (rankD (laneD i x) j) (rankD (laneD i y) j)

theorem checkD (w : StreamDef W) (p : Region M P) (q : Region M Q) (n : N M) :
    ChoiceDef M (CheckAt W P Q n) := by
  intro Γ A I X i x
  apply ((Num.const _).le i).and
  apply (q (oddD x)).imp
  apply (p (evenD x)).or
  apply D.exN
  apply D.exN
  let a := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  let z := a.cp b
  exact ((z.add z).lt i.up.up).and
    (okD w (evenD x.up.up) (oddD x.up.up) a b).neg

theorem checkL (p : Local n P) (q : Local n Q) (W : N M → Real M) (m) :
    Local m (CheckAt W P Q n m) := by
  rintro z z' e ⟨u,g⟩
  obtain ⟨a,b⟩ := split_agree (e.mono u)
  refine ⟨u,fun h => ?_⟩
  rcases g (q _ _ (fun i l => (b i l).symm) h) with h|⟨i,j,l,v⟩
  · exact .inl (p _ _ a h)
  obtain ⟨r,t⟩ := split_agree (e.mono (le_of_lt l))
  refine .inr ⟨i,j,l,?_⟩
  unfold PairOK
  rw [←rank_agree (lane_agree i (refl _) r),←rank_agree (lane_agree i (refl _) t)]
  exact v

theorem compact (u : Inside k) (p : Region M P) (q : Region M Q)
    (a : Local n P) (b : Local n Q)
    (forced : ∀ x y, graph k r x y → Q y → P x) :
    ∃ m, ∀ x y, Prefix (fun j => rank (stream k r j) m) m m x y → Q y → P x := by
  let W := stream k r
  let E := CheckAt W P Q n
  have grow {s t : N M} (l : s≤t) (z) (h : E s z) : E t z :=
    ⟨ll h.1 l,fun v => (h.2 v).imp id (fun ⟨i,j,e,f⟩ => ⟨i,j,tll e l,f⟩)⟩
  have all (z) : ∃ m, E m z := by
    by_cases t : ∃ i j, ¬PairOK W (evenPart z) (oddPart z) i j
    · obtain ⟨i,j,g⟩ := t
      exact ⟨plus (ev n) (S (ev (cp i j))),leP _ _,fun _ =>
        .inr ⟨i,j,Sle.mp (leQ _ _),g⟩⟩
    exact ⟨ev n,refl _,fun v => .inl (forced _ _
      (fun i j => bracket_cell (not_not.mp (fun h => t ⟨i,j,h⟩))) v)⟩
  obtain ⟨m,f⟩ := RR.Internal.bounded_stage (checkD (streamD u r) p q n) (checkL a b W)
    (fun _ _ => grow) all
  refine ⟨m,fun x y t e => ?_⟩
  have l := (f (join x y)).2
  rw [even_join,odd_join] at l
  apply (l e).resolve_right
  rintro ⟨i,j,h,v⟩
  have g : cp i j < m := llt (leP _ _) h
  exact v (smaller (le_of_lt (llt (cpR _ _) g)) (a:=lane i x) (b:=lane i y) (t:=W i)
    (t _ (llt (cpL _ _) g)))

theorem measure (u : Inside k) (p : Region M P) (q : Region M Q)
    (a : Local n P) (b : Local n Q)
    (forced : ∀ x y, graph k r x y → Q y → P x) :
    size Q n ≤ size P n + size P n := by
  obtain ⟨m,g⟩ := compact u p q a b forced
  have v : Inside (fun i => rank (stream k r i) m) :=
    graph_exists (rankD (streamD u r (Num.norm (V.root M))) (Num.const _))
  have z := product_bound p q v (fun i => rank_bound _ _) (leQ n (cp m m)) g
  rw [size_scale q b,size_scale p a,←plus_eq,←stretch_add] at z
  exact cancel_stretch z

theorem cost (u : Inside k) (r : Real M) : Inverse.Cost (graph k r) 1 := by
  intro n P Q p a q b h
  have t := measure u p q a b h
  have z := monotone (size Q n) t
  apply ll z
  rw [show size Q n*(size P n + size P n) =
    (size P n+size P n)*size Q n by grind]
  apply ll (monotone _ (size_le q n))
  rw [←mul_eq,times_comm,times_pow,←plus_eq,stretch_add]
  exact .inl (by rw [show (1:N M)=S 0 from rfl,stretch_s (stretch _ _),stretch_zero])

theorem preimage (u : Computes (bit x) k) (inc : ∀ i j, i<j → k i<k j)
    (h : MartinLof (join x r) y) :
    ∃ a, graph k r a y ∧ MartinLof (join x r) a :=
  Inverse.random_preimage
    (Pool.section_class (S:=fun r w => graph k r (evenPart w) (oddPart w))
      (effective u inc) r) (cost u.1 r) h

open Pool FirstJump.AttainmentInternal
theorem common_input {K : Real M → Real M → Prop} (o : BitOrder M)
    (u : Computes (bit x) k) (inc : ∀ i j, i<j → k i<k j)
    (c : JointClass x K) (e : ∃ r, Pool.Domain K r)
    (sections : ∀ r, Pool.Domain K r → MartinLof x r ∧
      ∃ t, o.rows.Minimum (K r) t ∧ MartinLof (join x r) t) :
    ∃ z, o.rows.Minimum (Pool.Domain (Pull K (graph k))) z ∧ MartinLof x z ∧
      PathClass (join x z) (Pull K (graph k) z) ∧ RR.Internal.Positive (Pull K (graph k) z) ∧
      ∀ r, Pull K (graph k) z r → MartinLof (join x z) r ∧ MartinLof (join x r) z ∧
        ∃ t, o.rows.Minimum (K r) t ∧ MartinLof (join x r) t ∧ graph k r z t :=
  second_minimization o.rows c (effective u inc) e sections
    (fun _ _ => strict _ _ _ _) (fun r _ => ⟨1,cost u.1 r⟩)

end Affine
end MartinLR.Transfer
