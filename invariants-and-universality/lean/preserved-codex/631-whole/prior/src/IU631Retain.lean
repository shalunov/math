import IU631Omit

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

theorem Full.definable (i : Function.Injective B.c) {S : Set β} (f : Full B S) :
    D B (fun a => a ∈ S) := by
  obtain ⟨e,v,_,rfl⟩ := f
  apply (D.some (A:=B) B ((v.comp (r:=Prod.snd) (V.snd B B)).eq (V.fst B B))).congr
  exact fun _ => exists_congr fun _ => i.eq_iff

def retain (b : Tag κ → ℕ) (S : Set (Tag κ)) : Set (Tag κ) :=
  {a | a ∈ S ∧ ∃ s : Fin 3 → Tag κ, Function.Injective s ∧ ∀ i, s i ∈ S ∧ b (s i) = b a}

def earlier (b : Tag κ → ℕ) (S : Set (Tag κ)) (a : Tag κ) :=
  ∃ c ∈ S, c < a ∧ b c = b a

def key (b : Tag κ → ℕ) (S : Set (Tag κ)) (a : Tag κ) :=
  Nat.pair (b a) (if earlier b S a then 1 else 0)

theorem retainD (hb : Num (K Z h) b) {S : Set (Tag κ)} (hs : Full (K Z h) S) :
    D (K Z h) (fun x => x ∈ retain b S) ∧ Num (K Z h) (key b S) := by
  let T := K Z h
  let L := vec T 3
  have d := hs.definable (ki Z h)
  constructor
  · apply d.and
    apply D.ex L
    apply ((injD T (ki Z h) 3).comp (r:=Prod.snd) (V.snd T L)).and
    apply everyF
    intro i
    have v := (entry T i).comp (r:=Prod.snd) (V.snd T L)
    exact (d.comp (B:=T.prod L) (r:=fun a => a.2 i) v).and
      ((hb.comp (B:=T.prod L) (f:=fun a => a.2 i) v).eq (hb.up L))
  · have e : D T (earlier b S) := by
      apply D.ex T
      apply (d.comp (r:=Prod.snd) (V.snd T T)).and
      exact (((V.snd T T).mem (V.fst T T)).congr
        (fun _ => Ordinal.toZFSet_mem_toZFSet_iff)).and
          ((hb.comp (f:=Prod.snd) (V.snd T T)).eq (hb.up T))
    exact hb.pair (Num.ite e (Num.const 1) (Num.const 0))

theorem lostKey {S : Set (Tag κ)} : Set.InjOn (key b S) (S \ retain b S) := by
  have lt (x y : Tag κ) (hx : x ∈ S \ retain b S) (hy : y ∈ S \ retain b S)
      (e : key b S x = key b S y) (xy : x < y) : False := by
    obtain ⟨k,l⟩ := Nat.pair_eq_pair.mp e
    have ey : earlier b S y := ⟨x,hx.1,xy,k⟩
    have ex : earlier b S x := by
      by_contra hh
      simp [ey,hh] at l
    obtain ⟨z,hz,zx,j⟩ := ex
    have zy := zx.trans xy
    apply hx.2
    refine ⟨hx.1,![z,x,y],?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ne_of_lt zx,ne_of_lt zy,ne_of_lt xy,
        ne_of_gt zx,ne_of_gt zy,ne_of_gt xy]
    · intro i
      fin_cases i
      · exact ⟨hz,j⟩
      · exact ⟨hx.1,rfl⟩
      · exact ⟨hy.1,k.symm⟩
  intro x hx y hy e
  rcases lt_trichotomy x y with u|u|u
  · exact (lt x y hx hy e u).elim
  · exact u
  · exact (lt y x hy hx e.symm u).elim

theorem retainedPad {S : Set (Tag κ)} (s : Fin 3 → Tag κ)
    (hs : ∀ i, s i ∈ retain b S) (one : ∀ i, b (s i) = b (s 0)) :
    ∃ t : Fin 3 → Tag κ, H b t ∧ (∀ i, t i ∈ S) ∧ (∀ i, ∃ j, s i = t j) := by
  let T := {a | a ∈ S ∧ b a = b (s 0)}
  obtain ⟨u,inj,sub⟩ := (hs 0).2
  have size : ∃ r : Finset (Tag κ), (r : Set (Tag κ)) ⊆ T ∧ r.card = 3 := by
    refine ⟨Finset.univ.image u,?_,by rw [Finset.card_image_of_injective _ inj]; simp⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact sub i
  obtain ⟨t,ht,ht',pos⟩ := pad (b:=b) le_rfl size
    (fun _ ha _ hc => ha.2.trans hc.2.symm) s (fun i => ⟨(hs i).1,one i⟩)
  exact ⟨t,ht,fun i => (ht' i).1,pos⟩

end IU631
