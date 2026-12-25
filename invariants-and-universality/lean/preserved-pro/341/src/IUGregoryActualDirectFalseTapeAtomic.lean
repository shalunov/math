import IUGregoryActualFreshMappedAtom
import IUGregoryActualFiniteUniversalTrace
import IUGregoryActualBoundedTypedConnectiveTruth

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawBinaryCompare {D : Type u} (zero one left right sign : D) : Prop :=
  (left=right ∧ sign=one) ∨ (left≠right ∧ sign=zero)

def RawEqualityAtomRead {D : Type u} (R : D→D→Prop)
    (zero one args env sign : D) : Prop :=
  ∃ a b x y,RawRunValue R args zero a ∧ RawRunValue R args one b ∧
    RawRunValue R env a x ∧ RawRunValue R env b y ∧ RawBinaryCompare zero one x y sign

def RawFalseTapeAtomicRead {D : Type u} (R : D→D→Prop)
    (zero one two root env sign : D) : Prop :=
  ∃ sym arity args,RawAtomFrame R root zero sym arity args ∧
    ((sym=zero ∧ arity=two ∧ RawEqualityAtomRead R zero one args env sign) ∨
     ((sym≠zero ∨ arity≠two) ∧ sign=zero))

namespace DeltaFormula

/-- Bounded continuation on a genuine row's value. Both the old
argument and the returned value are literal pair components. -/
def bindRunValueF {n : ℕ} (graph key : Fin n)
    (read : (Fin n→Fin (n+5))→Fin (n+5)→DeltaFormula (n+5)) : DeltaFormula n :=
  bExists graph (fun up row=>bindActualPair row (fun lift x y=>
    (DeltaFormula.equal x ((lift ∘ up) key)).and (read (lift ∘ up) y)))

theorem realize_bindRunValueF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (graph key : Fin n)
    (read : (Fin n→Fin (n+5))→Fin (n+5)→DeltaFormula (n+5))
    (t : Fin n→D) (Q : D→Prop)
    (hQ : ∀ row ss a rr b,
      (read (fun i=>i.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+4))).realize R
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t row) ss) a) rr) b) ↔ Q b) :
    (bindRunValueF graph key read).realize R t ↔ ∃ b,RawRunValue R (t graph) (t key) b ∧ Q b := by
  rw [bindRunValueF,realize_bExists]
  have extracted (row : D) :
      (bindActualPair (Fin.last n) (fun lift x y=>
        (DeltaFormula.equal x ((lift ∘ Fin.castSucc) key)).and (read (lift ∘ Fin.castSucc) y))).realize
        R (Fin.snoc t row) ↔ ∃ x y,ModelsSetPair R row x y ∧ x=t key ∧ Q y := by
    refine (realize_bindActualPair_of_exactRead R _ _ _
      (fun x y=>x=t key ∧ Q y) ?_).trans ?_
    · intro ss a rr b
      simp only [DeltaFormula.realize,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
      exact and_congr_right' (hQ row ss a rr b)
    · rw [Fin.snoc_last]
  simp only [extracted]
  constructor
  · rintro ⟨row,hr,x,y,hPair,rfl,h⟩
    exact ⟨y,⟨row,hr,hPair⟩,h⟩
  · rintro ⟨y,⟨row,hr,hPair⟩,h⟩
    exact ⟨row,hr,t key,y,hPair,rfl,h⟩

def rawBinaryCompareF {n : ℕ} (zero one left right sign : Fin n) : DeltaFormula n :=
  ((DeltaFormula.equal left right).and (.equal sign one)).bOr
    ((DeltaFormula.equal left right).neg.and (.equal sign zero))

theorem realize_rawBinaryCompareF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (zero one left right sign : Fin n) (t : Fin n→D) :
    (rawBinaryCompareF zero one left right sign).realize R t ↔
      RawBinaryCompare (t zero) (t one) (t left) (t right) (t sign) := by
  simp only [rawBinaryCompareF,RawBinaryCompare,realize_bOr,DeltaFormula.realize]

def rawEqualityAtomReadF {n : ℕ} (zero one args env sign : Fin n) : DeltaFormula n :=
  bindRunValueF args zero (fun a i=>
    bindRunValueF (a args) (a one) (fun b j=>
      bindRunValueF ((b ∘ a) env) (b i) (fun c x=>
        bindRunValueF ((c ∘ b ∘ a) env) (c j) (fun d y=>
          let up := d ∘ c ∘ b ∘ a
          rawBinaryCompareF (up zero) (up one) (d x) y (up sign)))))

theorem realize_rawEqualityAtomReadF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (zero one args env sign : Fin n) (t : Fin n→D) :
    (rawEqualityAtomReadF zero one args env sign).realize R t ↔
      RawEqualityAtomRead R (t zero) (t one) (t args) (t env) (t sign) := by
  unfold rawEqualityAtomReadF RawEqualityAtomRead
  refine (realize_bindRunValueF R _ _ _ _ (fun a=>
    ∃ b x y,RawRunValue R (t args) (t one) b ∧ RawRunValue R (t env) a x ∧
      RawRunValue R (t env) b y ∧ RawBinaryCompare (t zero) (t one) x y (t sign)) ?_).trans ?_
  · intro row ss a rr i
    refine (realize_bindRunValueF R _ _ _ _ (fun b=>
      ∃ x y,RawRunValue R (t env) i x ∧ RawRunValue R (t env) b y ∧
        RawBinaryCompare (t zero) (t one) x y (t sign)) ?_).trans ?_
    · intro row' ss' a' rr' j
      refine (realize_bindRunValueF R _ _ _ _ (fun x=>
        ∃ y,RawRunValue R (t env) j y ∧ RawBinaryCompare (t zero) (t one) x y (t sign)) ?_).trans ?_
      · intro row'' ss'' a'' rr'' x
        refine (realize_bindRunValueF R _ _ _ _ (fun y=>
          RawBinaryCompare (t zero) (t one) x y (t sign)) ?_).trans ?_
        · intro rr0 ss0 a0 rr1 y
          simp only [realize_rawBinaryCompareF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
        · simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
      · simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
        constructor
        · rintro ⟨x,hx,y,hy,hEq⟩
          exact ⟨x,y,hx,hy,hEq⟩
        · rintro ⟨x,y,hx,hy,hEq⟩
          exact ⟨x,hx,y,hy,hEq⟩
    · simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
      constructor
      · rintro ⟨b,hb,x,y,hx,hy,hEq⟩
        exact ⟨b,x,y,hb,hx,hy,hEq⟩
      · rintro ⟨b,x,y,hb,hx,hy,hEq⟩
        exact ⟨b,hb,x,y,hx,hy,hEq⟩
  · constructor
    · rintro ⟨a,ha,b,x,y,hb,hx,hy,hEq⟩
      exact ⟨a,b,x,y,ha,hb,hx,hy,hEq⟩
    · rintro ⟨a,b,x,y,ha,hb,hx,hy,hEq⟩
      exact ⟨a,ha,b,x,y,hb,hx,hy,hEq⟩

def rawFalseTapeAtomicReadF {n : ℕ} (zero one two root env sign : Fin n) : DeltaFormula n :=
  bindRawAtomFrame root (fun up tag sym arity args=>
    (DeltaFormula.equal tag (up zero)).and
      ((((DeltaFormula.equal sym (up zero)).and (.equal arity (up two))).and
        (rawEqualityAtomReadF (up zero) (up one) args (up env) (up sign))).bOr
        ((((DeltaFormula.equal sym (up zero)).neg).bOr ((DeltaFormula.equal arity (up two)).neg)).and
          (.equal (up sign) (up zero)))))

theorem realize_rawFalseTapeAtomicReadF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (zero one two root env sign : Fin n) (t : Fin n→D) :
    (rawFalseTapeAtomicReadF zero one two root env sign).realize R t ↔
      RawFalseTapeAtomicRead R (t zero) (t one) (t two) (t root) (t env) (t sign) := by
  unfold rawFalseTapeAtomicReadF bindRawAtomFrame RawFalseTapeAtomicRead
  let Q (sym arity args : D) : Prop :=
    (sym=t zero ∧ arity=t two ∧ RawEqualityAtomRead R (t zero) (t one) args (t env) (t sign)) ∨
      ((sym≠t zero ∨ arity≠t two) ∧ t sign=t zero)
  change _ ↔ ∃ sym arity args,RawAtomFrame R (t root) (t zero) sym arity args ∧ Q sym arity args
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag first=>
    ∃ sym second arity args,ModelsSetPair R first sym second ∧ ModelsSetPair R second arity args ∧
      tag=t zero ∧ Q sym arity args) ?_).trans ?_
  · intro ss tag rr first
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun sym second=>
      ∃ arity args,ModelsSetPair R second arity args ∧ tag=t zero ∧ Q sym arity args) ?_).trans ?_
    · intro ss' sym rr' second
      refine (realize_bindActualPair_of_exactRead R _ _ _ (fun arity args=>
        tag=t zero ∧ Q sym arity args) ?_).trans ?_
      · intro ss'' arity rr'' args
        simp only [Q,DeltaFormula.realize,realize_bOr,realize_rawEqualityAtomReadF,Function.comp_apply,
          Fin.snoc_castSucc,Fin.snoc_last,and_assoc]
      · rw [Fin.snoc_last]
    · rw [Fin.snoc_last]
      constructor
      · rintro ⟨sym,second,hS,arity,args,hA,h⟩
        exact ⟨sym,second,arity,args,hS,hA,h⟩
      · rintro ⟨sym,second,arity,args,hS,hA,h⟩
        exact ⟨sym,second,hS,arity,args,hA,h⟩
  · constructor
    · rintro ⟨tag,first,hF,sym,second,arity,args,hS,hA,rfl,h⟩
      exact ⟨sym,arity,args,⟨first,second,hF,hS,hA⟩,h⟩
    · rintro ⟨sym,arity,args,⟨first,second,hF,hS,hA⟩,h⟩
      exact ⟨t zero,first,hF,sym,second,arity,args,hS,hA,rfl,h⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindRunValueF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawFalseTapeAtomicReadF
