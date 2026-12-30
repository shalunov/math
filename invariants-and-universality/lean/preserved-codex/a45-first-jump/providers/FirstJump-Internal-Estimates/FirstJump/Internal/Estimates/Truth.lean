import FirstJump.Internal.Estimates.Paid
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)

theorem finite_paid (ad : AD M) (u : triple (1 : N M) ≤ ℓ) (t : Strip ℓ X)
    (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (b : InModel β) (v : L2.Graph G) (e : Inside row)
    (p : Later fun i => ∀ f : Frame M, f.level = i →
      f.Legal (action X) q → f.mean (L2.grid G row) n x q d ≤ Dyad.unit (S (S k))) :
    Thin (finiteClaim E β (fun z => Chart.record (G z)) (plan (L2.grid G row)) row n q x X d)
      (plus q.k k) := by
  obtain ⟨i,w⟩ := p
  let z := pos (plan (L2.grid G row)) d
  let j := plus i (plus d (S (plus q.k (S k))))
  let m := plus z j
  have o : i ≤ ev m := ll (ll (leP _ _) (leQ _ _)) (leP _ _)
  have h : d ≤ m := ll (ll (leP _ _) (leQ _ _)) (leQ _ _)
  have l : S (plus q.k (S k)) ≤ m := ll (ll (leQ _ _) (leQ _ _)) (leQ _ _)
  have a : q.k ≤ m := ll (leP _ _) (ll (.inr (next _)) l)
  obtain ⟨f,y⟩ := Layout.loss ad u (S (plus q.k k)) m
  let r := plus f (plus q.l z)
  have g : q.l ≤ r := ll (leP _ _) (leQ _ _)
  have pr : z ≤ r := ll (leQ _ _) (leQ _ _)
  have p := paid (x:=x) (X:=X) (n:=n) (d:=d) (j:=j) (k:=S k) s b v e
    (show m = plus z j from rfl) g (ll l (leP _ _))
    (w _ o (plane r m X) rfl (planeLegal g m X))
  rw [ps] at p
  have c : GridDef (L2.grid G row) := L2.grid_def v e
  have m' := y (sheet r m) rfl (leP f _) X t
  apply (p.either (lane_price 0 m')).sub
  intro y h'
  exact if α : (plane r m X).D (lane 0 y) then
    .inl (transfer_face c g a h pr (leP _ _) y α h') else .inr α

theorem true_price {P : Real M → Prop} {V : N M → Real M → Prop} (ad : AD M)
    (d : Region M P) (e : ChoiceDef M V)
    (lim : ∀ x, P x → ∃ i, ∀ j, i ≤ j → V j x)
    (price : Later fun i => Thin (V i) (S k)) : Thin P k := by
  let J := fun i x => P x → ∀ j, i ≤ j → V j x
  have u : ChoiceDef M J := by
    intro Γ A I X i x
    apply D.imp (d x)
    apply D.allN
    let j := Num.norm (IU823FO.V.last A)
    exact (i.up.le j).imp (e j x.up)
  have v : nested J := fun z _ q p j y => q p j (ll z y)
  have w (x) : ∃ i, J i x := by
    by_cases g : P x
    · obtain ⟨i,b⟩ := lim x g
      exact ⟨i,fun _ => b⟩
    exact ⟨0,fun a => (g a).elim⟩
  obtain ⟨i,l⟩ := price
  obtain ⟨j,g⟩ := eventual_all ad u v w (S k)
  exact ((l (plus i j) (leP _ _)).either g).sub (fun x t =>
    if y : J j x then .inl (y t _ (leQ _ _)) else .inr y)

theorem separated_claim (ad : AD M) (u : triple (1 : N M) ≤ ℓ)
    (b : InModel β) (bc : PrefixContinuous β) (v : L2.Graph G) (cont : L2.Continuous G)
    (e : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (y : Strip ℓ X) (w : Strip ℓ W)
    (h : Scalar.Internal.Separated X W ∨ Scalar.Internal.Separated W X) (k : N M) :
    ∃ N₀, ∀ n, N₀ ≤ n → ∀ q, q.Matches (action W) →
      cut E β (fun z => Chart.record (G z)) (plan (L2.grid G row)) row ℓ k n q X := by
  obtain ⟨m,l,i,t⟩ := separated_grid ad v cont e idx s y w h (S (S (S k)))
  let C := fun z => Chart.record (G z)
  let a := plan (L2.grid G row)
  have c : InModel C := fun z => chartD (v z)
  have r : Inside a := (clock (L2.grid_def v e)).inside
  refine ⟨l,fun n g q j => ⟨m,fun Z f z x => ?_⟩⟩
  apply true_price (V:=finiteClaim E β C a row n q x Z) ad
    (fun u => claimD E b c r e (Num.const _) (selectorD _) (RV.const _) (RV.const _) u)
    (finite_formula E b c r row n q x Z)
  · intro y p
    apply reaches bc _ p
    intro x l
    obtain ⟨m',d'⟩ := cont x l
    exact ⟨m',fun z' h' => d' _ (fun i l => (h' i l).symm)⟩
  refine ⟨i,fun d a' => ?_⟩
  rw [←ps]
  exact finite_paid ad u z s b v e ((t n g d a').map
    (fun p u t o r => u t o Z f z x q r j))

end FirstJump.Internal.Estimates
