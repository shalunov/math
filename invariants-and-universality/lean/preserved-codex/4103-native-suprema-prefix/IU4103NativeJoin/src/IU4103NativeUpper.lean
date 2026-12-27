import IU4103PrefixProgram
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ R j U u' v d e S T A B D J K P t b : V}


variable {X F : V}

/-- For the literal output K, the restricted quotient injects into the
interval row for arbitrary S,T, even when they are not a rule. -/
theorem PrefixProgram.restrictedUpper (p : PrefixProgram Q a θ R X P F)
    (H : ZF V) (oa : ord a) (tw : tower w a L C E Q) (G : PrefixGeometry Q a P)
    (r : val F j K) (hS : sub S θ) (hT : sub T θ)
    (su : sup j S u') (sv : sup j T v) (l : tail u' v d)
    (c : cls (row Q a) (meet K S) A) :
    emb (cls (el A) (meet K T)) (row Q d) := by
  have hj := (typed p.defined r).1
  have ca : cls (row Q a) (meet P u') A :=
    (clsCongr (fun _ _ => p.intersection r hS su)).mp c
  have ax (x : V) (hx : el A x) : row Q a x := by
    obtain ⟨_,_,m⟩ := ca
    exact ((m x).mp hx).1
  have ce : cls (el A) (meet K T) = cls (el A) (meet P v) :=
    funext fun _ => propext (clsCongr (fun x y hx hy =>
      p.intersection r hT sv (ax x hx) (ax y hy)))
  rw [ce]
  exact intervalUpper H oa tw G (ordSup oa hj.1 su) (ordSup oa hj.1 sv)
    (subSup oa hj.1 su) (subSup oa hj.1 sv) l ca

/-- All entries of one internal graph are legal and have the upper
bound for every observation. The graph itself does not select any
class representatives or injections. -/
theorem PrefixProgram.programUpper (p : PrefixProgram Q a θ R X P F)
    (H : ZF V) (oa : ord a) (tw : tower w a L C E Q) (hr : rules R θ)
    (G : PrefixGeometry Q a P) (r : val F j K) :
    IsUpper Q a θ R j K := by
  obtain ⟨hj,f⟩ := typed p.defined r
  have reads := ((p.reads j K).mp r).2.2
  have k := p.coordinate j K r
  refine ⟨⟨f,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨u,v⟩ := total hj.1 hi
    have sv := subOfLe oa (typed hj.1 v).2
    refine ⟨?_,?_,?_,?_⟩
    · rintro q ⟨B,b,hq⟩
      obtain ⟨_,_,_,m⟩ := (reads i B).mp b
      obtain ⟨x,y,hx,hy,hxy,_⟩ := (m q).mp hq
      exact ⟨x,y,(p.topRow x).mp hx,(p.topRow y).mp hy,hxy⟩
    · intro x hx
      have xX := (p.topRow x).mpr hx
      exact (k i u x x v).mpr ⟨xX,xX,fun t h => G.refl t (sv _ h) x hx⟩
    · intro x y s
      obtain ⟨hx,hy,b⟩ := (k i u x y v).mp s
      exact (k i u y x v).mpr ⟨hy,hx,fun t h => G.symm t (sv _ h) x y (b t h)⟩
    · intro x y z s q
      obtain ⟨hx,_,b⟩ := (k i u x y v).mp s
      obtain ⟨_,hz,c⟩ := (k i u y z v).mp q
      exact (k i u x z v).mpr ⟨hx,hz,fun t h => G.trans t (sv _ h) x y z (b t h) (c t h)⟩
  · intro q S T Z hq ruleST A c
    obtain ⟨hS,hT,_⟩ := ruleData hr hq ruleST
    obtain ⟨u,v,d,su,sv,l,b⟩ := hj.2 q S T Z hq ruleST
    exact compose H (p.restrictedUpper H oa tw G r hS hT su sv l c) b
  · intro U hU u d s l A c
    have ca : cls (row Q a) (meet P u) A :=
      (clsCongr (fun _ _ => p.intersection r hU s)).mp c
    exact compose H (topEmbedding H G ca)
      (intervalUpper H oa tw G (ordSup oa hj.1 s) oa (subSup oa hj.1 s) (fun _ b => b) l ca)

end IU4103
