import Inverse.Approximation
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : N M → Real M} {h : Fn M}

def depth (a : Fn M) (i n r : N M) :=
  a (cp (cp i r) (plus (S n) (S r)))

def piece (D₀ : N M → Real M) (a : Fn M) (i n r : N M) (X : Real M) :=
  stage (D₀ (cp i r)) 0 (depth a i n r) X

def thicken (D₀ : N M → Real M) (a : Fn M) (w l : N M) (X : Real M) :=
  ∀ j, j < hi w → ∃ m, m < l ∧ depth a (lo w) (hi w) (cp j m) ≤ l ∧
    ¬piece D₀ a (lo w) (hi w) (cp j m) X

theorem thickenShort (D₀ : N M → Real M) (a : Fn M) : short (thicken D₀ a) := by
  intro w l x y b p j s
  obtain ⟨m,g,h,t⟩ := p j s
  exact ⟨m,g,h,((stageL _ _ _).neg.upward h) _ _ b t⟩

theorem thickenInc (D₀ : N M → Real M) (a : Fn M) : increasing (thicken D₀ a) := by
  intro w m n l x p j t
  obtain ⟨k,h,y,b⟩ := p j t
  exact ⟨k,tll h l,ll y l,b⟩

theorem depthPC (p : Computes o f) (u : Computes o a) (v : Computes o b) (l : Computes o c) :
    Computes o (fun z => depth f (a z) (b z) (c z)) :=
  p.ap ((u.pair l).pair (v.succ.add l.succ))

theorem thickenPC (u : Computes (bit X) h) (d : Table D₀ h)
    (g : Computes (bit (jump X)) a) : finitePC (jump X) (thicken D₀ a) := by
  intro l m n b c v
  let P := fun z j => ∃ t, t < m z ∧ depth a (lo (l z)) (hi (l z)) (cp j t) ≤ m z ∧
    ¬piece D₀ a (lo (l z)) (hi (l z)) (cp j t) (sample (n z))
  let Q := fun z t => depth a (lo (l (lo z))) (hi (l (lo z))) (cp (hi z) t) ≤ m (lo z) ∧
    ¬piece D₀ a (lo (l (lo z))) (hi (l (lo z))) (cp (hi z) t) (sample (n (lo z)))
  apply checkEvery (T:=P) _ b.right
  apply checkSome (T:=Q) _ (c.ap ident.left)
  have r := b.ap ident.left.left
  have t := (ident (o:=bit (jump X))).left.right.pair ident.right
  have e := depthPC g r.left r.right t
  exact (Check.le e (c.ap ident.left.left)).both
    (tableStagePC (Computes.trans (le_jump X) u) d (r.left.pair t) e (v.ap ident.left.left)).neg

theorem thick_contains (u : Computes (bit X) h) (d : Table D₀ h) (v : Inside a)
    (p : piRow D₀ i Z) (n : N M) : ∃ l, thicken D₀ a (cp i n) l Z := by
  let H := fun j m => ¬ OpenAt (D₀ (cp i (cp j m))) 0 Z
  have r : SeqDef M H :=
    fun j m => (openTableD u d ((Num.const i).cp (j.cp m)) (RV.const Z)).neg
  obtain ⟨w,b⟩ := Consumer.finite_witness r n (fun j _ => p j)
  let L := fun j => plus (S (look w j)) (depth a i n (cp j (look w j)))
  have y : Inside L := by
    let j := Num.norm (V.root M)
    let t := (Num.const w).look j
    let s := j.cp t
    exact graph_exists (t.s.add ((FnV.fixed v).call (((Num.const i).cp s).cp
      ((Num.const (S n)).add s.s))))
  obtain ⟨l,g⟩ := finite_bound y n
  refine ⟨l,?_⟩
  simp only [thicken,lo_cp,hi_cp]
  intro j e
  exact ⟨look w j,Sle.mp (ll (leP _ _) (g j e)),ll (leQ _ _) (g j e),
    fun h => b j e (stage_open _ h)⟩

theorem thick_error (ad : AD M) (u : Computes (bit X) h) (d : Table D₀ h)
    (v : Inside a) (y : accurate D₀ a) (i n : N M) :
    Thin (fun x => ∃ r, OpenAt (D₀ (cp i r)) 0 x ∧ ¬ piece D₀ a i n r x) (S n) := by
  let H := fun r x => OpenAt (D₀ (cp i r)) 0 x ∧ ¬piece D₀ a i n r x
  have c : ChoiceDef M H := by
    intro Γ A w x l t
    let r := (Num.const i).cp l
    exact (openTableD u d r t).and (tableStageD u d r
      ((FnV.fixed v).call (r.cp ((Num.const (S n)).add l.s))) t).neg
  exact thin_sum ad c (fun _ => excess y _ _)

theorem thick_cheap (ad : AD M) (u : Computes (bit X) h) (d : Table D₀ h)
    (v : Inside a) (y : accurate D₀ a) (p : ∀ l, Thin (piRow D₀ i) l) (k : N M) :
    ∃ n, Thin (fun x => ∃ l, thicken D₀ a (cp i n) l x) k := by
  obtain ⟨t,g⟩ := finiteCheap ad u d p (S k)
  let n := plus t k
  have s := cheaper (thick_error ad u d v y i n) (monoS (leQ t k))
  refine ⟨n,(g.either s).sub ?_⟩
  rintro x ⟨l,hx⟩
  simp only [thicken,lo_cp,hi_cp] at hx
  by_cases e : ∃ r, OpenAt (D₀ (cp i r)) 0 x ∧ ¬ piece D₀ a i n r x
  · exact .inr e
  left
  intro j l
  obtain ⟨m,_,_,q⟩ := hx j (tll l (leP _ _))
  exact ⟨m,fun z => e ⟨_,z,q⟩⟩

end Inverse
