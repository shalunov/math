import IU4103Interval
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

theorem ruleData {R θ p S T Z : V} (r : rules R θ) (hp : p ∈ R) (k : rule p S T Z) :
    sub S θ ∧ sub T θ ∧ ¬ void Z := by
  obtain ⟨s,t,z,⟨b,g,h⟩,l⟩ := r p hp
  obtain ⟨c,u,v⟩ := k
  obtain ⟨rfl,rfl⟩ := pairInj v h
  obtain ⟨rfl,rfl⟩ := pairInj u g
  exact l

theorem clsCongr {A : V → Prop} {m n : V → V → Prop} {B : V}
    (e : ∀ x y, A x → A y → (m x y ↔ n x y)) :
    cls A m B ↔ cls A n B := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,fun y => (h y).trans (and_congr_right (e x y hx))⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,fun y => (h y).trans (and_congr_right fun hy => (e x y hx hy).symm)⟩

def IsUpper (Q a θ R j K : V) := legal Q a θ R K ∧
  ∀ U, sub U θ → ∀ u d, sup j U u → tail u a d →
    ∀ A, cls (row Q a) (meet K U) A → emb (el A) (row Q d)

/-- One internal family for a fixed admissible j. Geometry is required only for
forward intervals. The whole-class and reverse-interval cases are derived. -/
theorem fixedVectorUpperOfGeometry (H : ZF V) {w a L C E Q θ R j P : V}
    (ha : ord a) (ht : tower w a L C E Q) (r : rules R θ)
    (G : PrefixGeometry Q a P) (hj : adm Q a θ R j) :
    ∃ K, IsUpper Q a θ R j K := by
  obtain ⟨D,hD⟩ := total ht.2.2.1 (x := a) (.inr rfl)
  have dom (x : V) : row Q a x ↔ x ∈ D := by
    constructor
    · rintro ⟨B,k,l⟩
      exact (unique ht.2.2.1 k hD) ▸ l
    · exact fun h => ⟨D,hD,h⟩
  obtain ⟨K,f,e,k⟩ := prefixFamily (P := P) (D := D) H hj.1
  have m {S u : V} (hs : sub S θ) (hu : sup j S u) (x y : V)
      (hx : row Q a x) (hy : row Q a y) :
      meet K S x y ↔ meet P u x y :=
    joint hj.1 k hs hu ((dom x).mp hx) ((dom y).mp hy)
  refine ⟨K,⟨f,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨v,hv⟩ := total hj.1 hi
    have sv := subOfLe ha (typed hj.1 hv).2
    refine ⟨?_,?_,?_,?_⟩
    · rintro p ⟨B,b,hp⟩
      obtain ⟨_,_,_,q⟩ := (e i B).mp b
      obtain ⟨x,y,hx,hy,hxy,_⟩ := (q p).mp hp
      exact ⟨x,y,(dom x).mpr hx,(dom y).mpr hy,hxy⟩
    · intro x hx
      exact (k i v x x hv).mpr ⟨(dom x).mp hx,(dom x).mp hx,
        fun t h => G.refl t (sv _ h) x hx⟩
    · intro x y p
      obtain ⟨hx,hy,b⟩ := (k i v x y hv).mp p
      exact (k i v y x hv).mpr ⟨hy,hx,fun t h => G.symm t (sv _ h) x y (b t h)⟩
    · intro x y z p q
      obtain ⟨hx,_,b⟩ := (k i v x y hv).mp p
      obtain ⟨_,hz,c⟩ := (k i v y z hv).mp q
      exact (k i v x z hv).mpr ⟨hx,hz,
        fun t h => G.trans t (sv _ h) x y z (b t h) (c t h)⟩
  · intro p S T Z hp hr A hA
    obtain ⟨hs,hT,_⟩ := ruleData r hp hr
    obtain ⟨u,v,d,s,t,l,b⟩ := hj.2 p S T Z hp hr
    have ca := (clsCongr (m hs s)).mp hA
    have ax (x : V) (hx : el A x) : row Q a x := by
      obtain ⟨_,_,c⟩ := ca
      exact ((c x).mp hx).1
    have ce : cls (el A) (meet K T) = cls (el A) (meet P v) :=
      funext fun _ => propext (clsCongr (fun x y hx hy => m hT t x y (ax x hx) (ax y hy)))
    rw [ce]
    exact compose H (intervalUpper H ha ht G (ordSup ha hj.1 s) (ordSup ha hj.1 t)
      (subSup ha hj.1 s) (subSup ha hj.1 t) l ca) b
  · intro U hU u d s l A hA
    have ca := (clsCongr (m hU s)).mp hA
    exact compose H (topEmbedding H G ca)
      (intervalUpper H ha ht G (ordSup ha hj.1 s) ha (subSup ha hj.1 s) (fun _ b => b) l ca)
end IU4103
