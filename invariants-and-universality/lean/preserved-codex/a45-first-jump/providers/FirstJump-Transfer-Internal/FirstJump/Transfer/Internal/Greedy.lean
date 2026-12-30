import FirstJump.Transfer.Internal.Cover

/-! A finite family is a bounded definable set of indices. The induction
ranges over internal subfamilies coded as reals of the same model. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500
variable {k m n : N M} {p e : N M → Prop} {x y d : Fn M} {v : Real M}

def price (k : N M) (p e : N M → Prop) (x y d : Fn M) :=
  count (unionBand p y (wide k d)) ≤ stretch (six (count (paid p e x d))) k

def claim (k : N M) (p e : N M → Prop) (x y d : Fn M) (n : N M) :=
  ∀ v : Real M, count (selected p v) ≤ n → price k (selected p v) e x y d

theorem claimD (a : LocalPred M p) (r : LocalPred M e) (u : Inside x)
    (t : Inside y) (g : Inside d) (k : N M) :
    D (base M) (fun z => claim k p e x y d (asN M z)) := by
  apply allR
  let n := (Num.norm (V.root M)).up
  let v := RV.view (V.last (base M))
  let i := Num.norm (V.last (base M).up)
  apply D.imp
  · exact (countD (P:=fun z => selected p (view M z.2)) (selectD a v.up i)).le n
  have c := countD (P:=fun z => unionBand (selected p (view M z.2)) y (wide k d))
    (unionD a t (wideIn g k) v.up i)
  have b := countD (P:=fun z => paid (selected p (view M z.2)) e x d)
    ((r i).and (unionD a u g v.up i))
  exact c.le (stretchD (sixD b) (Num.const _))

theorem empty_price (h : ¬∃ i, p i) : price k p e x y d := by
  unfold price
  rw [(Card.zero (P:=unionBand p y (wide k d)) (fun _ ⟨i,t,_⟩ => h ⟨i,t⟩)).value]
  exact zle _

theorem six_mono (h : m ≤ n) : six m ≤ six n := three_mono (sum_mono h h)

theorem greedy_mask (a : LocalPred M p) (b : Bounded p) (r : LocalPred M e)
    (u : Inside x) (t : Inside y) (g : Inside d) (ho : Ordered k x y p)
    (nz : ∀ i, p i → 0 < d i)
    (cost : ∀ i, p i → d i ≤ plus (count (part e (x i) (d i))) (count (part e (x i) (d i))))
    (n : N M) : claim k p e x y d n := by
  apply D.ind (r:=claim k p e x y d) (claimD a r u t g k) _ _ n
  · intro v l
    apply empty_price
    rintro ⟨i,w⟩
    have c := (Card.one (a:=i) (P:=fun j => j = i) fun _ => Iff.rfl).subset
      (counted (selectL a v) (selectB b v)) (fun _ h => h.symm ▸ w)
    exact lt0 _ (Sle.mp (ll c l))
  intro n ih v l
  by_cases h : ∃ i, selected p v i
  · obtain ⟨i,s,mx⟩ := maximum (selectL a v) (selectB b v) g h
    obtain ⟨w,eq⟩ := remove a u g i v
    have short : count (selected p w) < count (selected p v) := by
      apply card_less (counted (selectL a w) (selectB b w)) (counted (selectL a v) (selectB b v))
        (fun j q => ((eq j).mp q).1) s
      intro e
      have z : x i < plus (x i) (d i) := by simpa only [p0] using strictR (x i) (nz i s.1)
      exact ((eq i).mp e).2 ⟨z,z⟩
    have rest := ih w (ltS.mp (tll short l))
    have c := three_mono (stretch_mono k (cost _ s.1))
    rw [stretch_add] at c
    change three (stretch (d i) k) ≤ six (stretch (count (part e (x i) (d i))) k) at c
    rw [six_stretch] at c
    apply ll (cover_step a b t g s ho mx eq)
    apply ll (sum_mono c rest)
    rw [← stretch_add,← six_add]
    exact stretch_mono _ (six_mono (pay_step a b r u g s eq))
  exact empty_price h

/-- Longest-interval covering. In mesh units the expansion factor is
two to the internal power k. No external finiteness of the model is used. -/
theorem greedy (a : LocalPred M p) (b : Bounded p) (r : LocalPred M e) (l : Bounded e)
    (u : Inside x) (t : Inside y) (g : Inside d) (ho : Ordered k x y p)
    (nz : ∀ i, p i → 0 < d i)
    (cost : ∀ i, p i → d i ≤ plus (count (part e (x i) (d i))) (count (part e (x i) (d i)))) :
    count (unionBand p y (wide k d)) ≤ stretch (six (count e)) k := by
  obtain ⟨v,h⟩ := mask a
  have eq : selected p v = p := funext fun i => propext
    ⟨And.left,fun w => ⟨w,(h i).mpr w⟩⟩
  have z := greedy_mask a b r u t g ho nz cost (count (selected p v)) v (refl _)
  rw [eq] at z
  exact ll z (stretch_mono _ (six_mono
    ((paidC r a b u g).subset (counted r l) (fun _ s => s.1))))

def shift (j k : N M) := S (S (S (plus j k)))

/-- The book's levels use the exponent S j. This is the index n+k+3
in the paper after converting levels to zero-based indexing. -/
theorem shift_cost {j k a b n : N M} (cost : a ≤ stretch (six b) k)
    (budget : stretch b (S (shift j k)) ≤ pow n) :
    stretch a (S j) ≤ pow n := by
  apply ll (stretch_mono (S j) (ll cost (stretch_mono k (six_le_eight b))))
  rw [← stretch_assoc,← stretch_assoc]
  have h : plus (S (S 1)) (plus k (S j)) = S (shift j k) := by
    simp only [shift,show (1:N M) = S 0 from rfl,sp,zp,ps,comm k j]
  rwa [h]

end FirstJump.Transfer.Internal
