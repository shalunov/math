import HeadReplies

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

/-- An open tape code uses the existing array interpretation at row zero.
In particular, this is a code in M even when M has only countably many reals. -/
def OpenTape (Z : TransitiveZF M) (U : Set Tape) :=
  ∃ w : Cover M, ∀ x : ℕ → Tape, x ∈ opens (numIndex Z) w 0 ↔ x 0 ∈ U

theorem openTape_of_tests (Z : TransitiveZF M) (U : Set Tape) (p : ℕ → R M → Prop)
    (hp : D ((N Z).prod (Box.real Z)) (fun t => p t.1 t.2))
    (sound : ∀ k r, p k r → ∀ x : Tape, (∀ j < k, x j = r.val j) → x ∈ U)
    (full : ∀ x ∈ U, ∃ k, 0 < k ∧ ∀ r : R M, (∀ j < k, x j = r.val j) → p k r) :
    OpenTape Z U := by
  let G := (maps (naturals Z) (reals Z)).toBox
  let P := (N Z).prod G
  let T := (N Z).prod P
  have k := (V.fst (N Z) G).comp (r:=Prod.snd) (V.snd (N Z) P)
  have a := (V.snd (N Z) G).comp (r:=Prod.snd) (V.snd (N Z) P)
  have t := evalM (A:=naturals Z) (B:=reals Z) (f:=fun t : ℕ × ℕ × Listing Z => t.2.2)
    (x:=fun _ => 0) a (V.const (Z.natural 0))
  have d := hp.comp (r:=fun u : ℕ × ℕ × Listing Z => (u.2.1,u.2.2 0)) (k.pairing t)
  have nk : Num T (fun t => t.2.1) := k
  obtain ⟨w,hw,h⟩ := (((Num.const 0).lt nk).and d).set
  refine ⟨⟨w,hw⟩,fun x => ?_⟩
  constructor
  · rintro ⟨l,s,u,v⟩
    obtain ⟨⟨n,j,b⟩,⟨hj,hb⟩,e⟩ := (h _).mp u
    have e' : pair (nat j) (G.c b) = pair (nat l) (G.c s) := (ZFSet.pair_injective e).2
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_injective e'
    obtain rfl := IU1082.nat_injective e₁
    obtain rfl := (maps (naturals Z) (reals Z)).inj e₂
    exact sound j _ hb _ (v 0 hj)
  · intro hx
    obtain ⟨k,hk,he⟩ := full _ hx
    obtain ⟨i,hi⟩ := approxCentre (numIndex Z) x k
    let c := centre (numIndex Z) i
    exact ⟨k,c,(h _).mpr ⟨(0,k,c),⟨hk,he (c 0) (hi 0 hk)⟩,rfl⟩,hi⟩

/-- A point of a coded compact set can be chosen inside M. This is
also valid with two independently prescribed closed conditions. -/
theorem closed_pair (e : Numbering A) (w v : Cover M) (n m i : ℕ)
    (h : Possible e w v n m i) :
    ∃ s : Samples A, arr s ∈ cylinder e (lengthAt i) (pt e i) ∧
      arr s ∉ opens e w n ∧ arr s ∉ opens e v m := by
  let P := Possible e w v n m
  let step (_ a b : ℕ) := Extends e a b ∧ P b
  let B := (N Z).prod (N Z)
  have j := Num.last B
  have d := (codedExtends e ((Num.last (N Z)).up (N Z)) j).and (codedPossible e w v n m j)
  have go (l a : ℕ) (ha : P a) : ∃ b, step l a b := by
    obtain ⟨x,hx,p,q⟩ := ha
    obtain ⟨b,hb,_,xb⟩ := extendAt (e:=e) (i:=a) hx 0
    exact ⟨b,hb,x,xb,p,q⟩
  let restricted := fun a => P a ∧ lengthAt i ≤ lengthAt a ∧
    arr (pt e a) ∈ cylinder e (lengthAt i) (pt e i)
  let test := fun l a b => step l a b ∧ lengthAt i ≤ lengthAt b ∧
    arr (pt e b) ∈ cylinder e (lengthAt i) (pt e i)
  have dt := d.and (((Num.const (lengthAt i)).le j.left).and
    (codedCylinder e (r:=fun a => pt e a.2) (s:=fun _ => pt e i)
      (codedCentre e j.right) (codedCentre e (Num.const i.unpair.2)) (Num.const (lengthAt i))))
  have advance (l a : ℕ) (ha : restricted a) : ∃ b, test l a b := by
    obtain ⟨b,hb⟩ := go l a ha.1
    exact ⟨b,hb,ha.2.1.trans hb.1.1.le,through ha.2.1 ha.2.2 hb.1.2⟩
  obtain ⟨c,hc,hp,he⟩ := branch (Z:=Z) restricted i ⟨h,le_rfl,fun _ _ _ _ => rfl⟩ test dt
    advance (fun _ _ _ t => ⟨t.1.2,t.2⟩)
  obtain ⟨s,hs⟩ := limit_point e hc fun l => (he l).1.1
  have grow : StrictMono (fun l => lengthAt (c l)) :=
    strictMono_nat_of_lt_succ fun l => (he l).1.1.1
  have avoid (u : Cover M) (d : ℕ)
      (sub : ∀ r, r ∉ opens e w n → r ∉ opens e v m → r ∉ opens e u d) :
      arr s ∉ opens e u d := by
    rintro ⟨l,b,hb,sb⟩
    obtain ⟨x,hx,hw,hv⟩ := (hp l).1
    have hit : Hits e u d (lengthAt (c l)) (arr s) := ⟨l,b,grow.id_le l,hb,sb⟩
    exact sub x hw hv ((fromPoint hit (hs l)).mem hx)
  exact ⟨s,through (hp 0).2.1 (hp 0).2.2 (hs 0),avoid w n (fun _ a _ => a),
    avoid v m (fun _ _ b => b)⟩

theorem tapes_outside {U V : Set Tape} (hu : OpenTape Z U) (hv : OpenTape Z V)
    {x : Tape} (hx : x ∉ U) (hy : x ∉ V) : ∃ y : R M, y.val ∉ U ∧ y.val ∉ V := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have h : Possible (numIndex Z) w v 0 0 (Nat.pair 0 0) := by
    refine ⟨fun _ => x,?_,mt (hw _).mp hx,mt (hv _).mp hy⟩
    intro i hi
    simp [lengthAt] at hi
  obtain ⟨s,_,hs,ht⟩ := closed_pair _ _ _ _ _ _ h
  exact ⟨s 0,mt (hw (arr s)).mpr hs,mt (hv (arr s)).mpr ht⟩

end InternalRHead
