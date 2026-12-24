import IUPrimeExtensionAnalyticBank

open Set Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

abbrev PrimeWitnessTape := ℕ → Bool × Bool × ℕ
abbrev PrimeWord (n : ℕ) := Fin n → Bool
abbrev PrimeBudget (n : ℕ) := Fin (n+1) → ℕ

def tapeX (z : PrimeWitnessTape) : Cantor := fun i => (z i).1
def tapeY (z : PrimeWitnessTape) : Cantor := fun i => (z i).2.1
def tapeWitness (z : PrimeWitnessTape) : PrimeDelay := fun i => (z i).2.2

theorem continuous_tapeX : Continuous tapeX :=
  continuous_pi (fun i => continuous_fst.comp (continuous_apply i))
theorem continuous_tapeY : Continuous tapeY :=
  continuous_pi (fun i => continuous_fst.comp (continuous_snd.comp (continuous_apply i)))
theorem continuous_tapeWitness : Continuous tapeWitness :=
  continuous_pi (fun i => continuous_snd.comp (continuous_snd.comp (continuous_apply i)))

def tapeMake (x y : Cantor) (b : PrimeDelay) : PrimeWitnessTape :=
  fun i => (x i,y i,b i)

@[simp] theorem tapeMake_X (x y : Cantor) (b : PrimeDelay) :
    tapeX (tapeMake x y b) = x := rfl
@[simp] theorem tapeMake_Y (x y : Cantor) (b : PrimeDelay) :
    tapeY (tapeMake x y b) = y := rfl
@[simp] theorem tapeMake_W (x y : Cantor) (b : PrimeDelay) :
    tapeWitness (tapeMake x y b) = b := rfl

def wordRead (n : ℕ) (x : Cantor) : PrimeWord n := fun i => x i

theorem continuous_wordRead (n : ℕ) : Continuous (wordRead n) :=
  continuous_pi (fun i => continuous_apply (i : Fin n).val)

theorem ext_wordRead {x y : Cantor} (h : ∀ n,wordRead n x = wordRead n y) : x = y := by
  funext k
  exact congrFun (h (k+1)) ⟨k,Nat.lt_succ_self _⟩

structure ClosedEdgePresentation (E : Cantor → Cantor → Prop) where
  edges : Set PrimeWitnessTape
  closed : IsClosed edges
  diagonal : ∀ x,tapeMake x x (fun _=>0) ∈ edges
  reverse : ∀ z∈edges,tapeMake (tapeY z) (tapeX z) (tapeWitness z) ∈ edges
  represents : ∀ x y,E x y ↔ ∃ s,tapeMake x y s ∈ edges

theorem closedEdgePresentation_of_borel {E : Cantor → Cantor → Prop}
    (hE : MeasurableSet {p : Cantor × Cantor | E p.1 p.2})
    (hrefl : ∀ x,E x x) (hsymm : ∀ x y,E x y → E y x) :
    Nonempty (ClosedEdgePresentation E) := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  have hA := hE.analyticSet
  rw [AnalyticSet] at hA
  rcases hA with hbad|⟨f,hf,hfE⟩
  · have h : ((fun _=> false),(fun _=>false)) ∈ {p : Cantor × Cantor | E p.1 p.2} := hrefl _
    rw [hbad] at h
    exact False.elim h
  let direct : Set PrimeWitnessTape := {z | f (tapeWitness z) = (tapeX z,tapeY z)}
  let rev : PrimeWitnessTape → PrimeWitnessTape := fun z =>
    tapeMake (tapeY z) (tapeX z) (tapeWitness z)
  let zero : Set PrimeWitnessTape := {z | tapeX z = tapeY z ∧ tapeWitness z = (fun _=>0)}
  have hRev : Continuous rev := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_tapeY).prodMk
      (((continuous_apply i).comp continuous_tapeX).prodMk
       ((continuous_apply i).comp continuous_tapeWitness))
  have hd : IsClosed direct := isClosed_eq (hf.comp continuous_tapeWitness)
    (continuous_tapeX.prodMk continuous_tapeY)
  have hz : IsClosed zero := (isClosed_eq continuous_tapeX continuous_tapeY).inter
    (isClosed_eq continuous_tapeWitness continuous_const)
  refine ⟨⟨(direct ∪ rev ⁻¹' direct) ∪ zero,
    (hd.union (hd.preimage hRev)).union hz, ?_,?_, ?_⟩⟩
  · intro x
    exact Or.inr ⟨rfl,rfl⟩
  · intro z h
    have hh : rev (rev z) = z := by
      funext i
      rcases e : z i with ⟨a,b,c⟩
      simp [rev,tapeMake,tapeX,tapeY,tapeWitness,e]
    rcases h with (h|h)|h
    · apply Or.inl
      apply Or.inr
      change rev (rev z) ∈ direct
      rw [hh]
      exact h
    · exact Or.inl (Or.inl (show rev z ∈ direct from h))
    · exact Or.inr ⟨h.1.symm,h.2⟩
  · intro x y
    constructor
    · intro e
      have h : (x,y) ∈ range f := hfE ▸ (show (x,y)∈{p : Cantor × Cantor | E p.1 p.2} from e)
      obtain ⟨s,hs⟩ := h
      exact ⟨s,Or.inl (Or.inl hs)⟩
    · rintro ⟨r,(h|h)|h⟩
      · have hx : (x,y) ∈ range f := ⟨r,h⟩
        rw [hfE] at hx
        exact hx
      · apply hsymm
        have hx : (y,x) ∈ range f := ⟨r,h⟩
        rw [hfE] at hx
        exact hx
      · change x = y ∧ r = (fun _=>0) at h
        rw [h.1]
        exact hrefl y

namespace ClosedEdgePresentation

variable {E : Cantor → Cantor → Prop} (P : ClosedEdgePresentation E)

def shortEdge (n : ℕ) (w : PrimeBudget n) (u v : PrimeWord n) : Prop :=
  ∃ z∈P.edges,wordRead n (tapeX z) = u ∧ wordRead n (tapeY z) = v ∧
    ∀ i : Fin n,tapeWitness z i ≤ w i.succ

theorem shortEdge_refl (n : ℕ) (w : PrimeBudget n) (u : PrimeWord n) :
    P.shortEdge n w u u := by
  let x : Cantor := fun i=>if h:i<n then u ⟨i,h⟩ else false
  have h : wordRead n x = u := by funext i; exact dite_eq_left i.isLt
  exact ⟨tapeMake x x (fun _=>0),P.diagonal x,h,h,fun _=>Nat.zero_le _⟩

theorem shortEdge_symm {n : ℕ} {w : PrimeBudget n} {u v : PrimeWord n}
    (h : P.shortEdge n w u v) : P.shortEdge n w v u := by
  obtain ⟨z,hz,hx,hy,hb⟩ := h
  exact ⟨tapeMake (tapeY z) (tapeX z) (tapeWitness z),P.reverse z hz,hy,hx,hb⟩

theorem shortEdge_mono {n : ℕ} {w b : PrimeBudget n} {u v : PrimeWord n}
    (h : P.shortEdge n w u v) (le : ∀ i,w i ≤ b i) : P.shortEdge n b u v := by
  obtain ⟨z,hz,hx,hy,hb⟩ := h
  exact ⟨z,hz,hx,hy,fun i => (hb i).trans (le i.succ)⟩

end ClosedEdgePresentation

def exactWalk {X : Type*} (R : X → X → Prop) (m : ℕ) (u v : X) : Prop :=
  ∃ z : ℕ → X,z 0 = u ∧ z m = v ∧ ∀ i<m,R (z i) (z (i+1))

theorem exactWalk_zero {X : Type*} {R : X → X → Prop} (u : X) : exactWalk R 0 u u :=
  ⟨fun _=>u,rfl,rfl,fun i hi=>(Nat.not_lt_zero i hi).elim⟩

theorem exactWalk_zero_eq {X : Type*} {R : X → X → Prop} {x y : X}
    (h : exactWalk R 0 x y) : x = y := by
  obtain ⟨_,hx,hy,_⟩ := h
  exact hx.symm.trans hy

theorem exactWalk_single {X : Type*} {R : X → X → Prop} {x y : X}
    (h : R x y) : exactWalk R 1 x y := by
  exact ⟨fun i => if i=0 then x else y,by simp,by simp,fun i hi=>by
    obtain rfl : i=0 := by omega
    simpa using h⟩

theorem exactWalk_mono {X : Type*} {R S : X → X → Prop} {m : ℕ} {u v : X}
    (h : exactWalk R m u v) (inc : ∀ x y,R x y → S x y) : exactWalk S m u v := by
  obtain ⟨p,hp,hq,hr⟩ := h
  exact ⟨p,hp,hq,fun i hi => inc _ _ (hr i hi)⟩

theorem exactWalk_reverse {X : Type*} {R : X → X → Prop} {m : ℕ} {u v : X}
    (h : exactWalk R m u v) (symm : ∀ x y,R x y → R y x) : exactWalk R m v u := by
  obtain ⟨p,hp,hq,hr⟩ := h
  refine ⟨fun i => p (m-i),by simpa using hq,by simpa using hp,?_⟩
  intro i hi
  have key : m-(i+1)+1=m-i := by omega
  change R (p (m-i)) (p (m-(i+1)))
  rw [← key]
  exact symm _ _ (hr _ (by omega))

theorem exactWalk_append {X : Type*} {R : X → X → Prop} {m n : ℕ} {x y z : X}
    (a : exactWalk R m x y) (b : exactWalk R n y z) : exactWalk R (m+n) x z := by
  obtain ⟨p,hp,hq,hr⟩ := a
  obtain ⟨q,gp,gq,gr⟩ := b
  let z' (i : ℕ) := if i < m then p i else q (i-m)
  have splice : z' m = p m := by simpa [z',hq] using gp
  refine ⟨z',?_,?_,?_⟩
  · by_cases h : 0<m
    · simpa [z',h] using hp
    · obtain rfl : m=0 := by omega
      exact splice.trans hp
  · simpa [z',show ¬ m+n<m by omega] using gq
  · intro i hi
    by_cases h : i<m
    · by_cases hh : i+1<m
      · simpa [z',h,hh] using hr i h
      · obtain eq : i+1=m := by omega
        rw [eq,splice,← eq]
        simpa [z',h] using hr i h
    · have hh : ¬ i+1<m := by omega
      have e : i+1-m=i-m+1 := by omega
      simpa [z',h,hh,e] using gr (i-m) (by omega)

theorem exactWalk_more {X : Type*} {R : X → X → Prop} {m n : ℕ} {x y : X}
    (h : exactWalk R m x y) (le : m ≤ n) (refl : ∀ x,R x x) : exactWalk R n x y := by
  have p : exactWalk R (n-m) y y := ⟨fun _=>y,rfl,rfl,fun _ _=>refl _⟩
  have z := exactWalk_append h p
  rwa [show m+(n-m)=n by omega] at z

end InvariantsUniversality.PrimeExtension
