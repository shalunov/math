import Maximum824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

variable {N : Sets.{u}} (j : Inner M N)
open UnionCode

def maximalReading (Q V S W E q a b T f : M.obj) :=
  maximalName j.inside Q V S W E q a b T f ∧
  (∃ A B k g, events M A ∧ events M B ∧ code M k ∧ reads_bits M A k ∧
    represented M k g ∧ Word.allBasic j.inside g ∧ namesReal M Q T g ∧ decides M V T A B g ∧
    coinNull M (fun x => M.app f x ≠ M.app g x)) ∧
  ∃ p F, represented M p f ∧ represented N (j.i p) F ∧
    Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
    (∀ x, real M x → N.app F (j.i x) = j.i (M.app f x)) ∧
    (∀ side, rankedSearch j W E q a f F side) ∧
    chooses j.outside (j.i W) (j.i E) (j.i q) (j.i a) F

theorem ranked_maximum (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cl : classes M C Q V) (rn : randomName M Q S)
    (cq : code M q) (w : works M W) (t : turns M E) :
    ∃ a b T f, maximalReading j Q V S W E q a b T f := by
  obtain ⟨a,b,T,f,m⟩ := maximum_name j.inside z wo cl rn cq w t
  have u := m.2.1
  obtain ⟨A,B,k,g,ac,bc,c,r,s,l,y,d⟩ := bit_names j.inside z wo cl u.1
  obtain ⟨p,e⟩ := (codedMap_iff _).mp u.2.1
  obtain ⟨F,v⟩ := j.outside.read_function ((j.code_iff _).mpr e.2.1)
  obtain ⟨f',f'',i⟩ := j.restrict_read v
  obtain rfl := j.inside.unique_read e f''
  have o := transfer_on (E:=E) j cq e v m.1.1 w
  refine ⟨a,b,T,_,m,⟨A,B,k,g,ac,bc,c,r,s,l,y,d,simultaneous_agreement j.inside z wo cl u y⟩,
    p,F,e,v,(Word.allBasic_iff ..).mpr u.2.1,(Word.allBasic_iff ..).mpr
      ((codedMap_iff _).mpr ⟨_,v⟩),i,o.1,o.2.mpr m.1.2.2.1⟩

def probabilityBoard (p q : M.obj) :=
  code M q ∧ absoluteness M p q ∧ acrossCones j p ∧
  (∀ y, real M y → ideal M p y) ∧
  (∀ r, real M r → cone M (fun x => I M q x r ∧ across M p x r ∧ I M p x r)) ∧
  ∃ C Q V S W E a b T f,
    classes M C Q V ∧
    (∀ X, M.sub X Q → ∃ U, familySup M Q X U) ∧
    randomCalculus j.inside Q V S ∧ candidates j Q V S q ∧
    works M W ∧ works N (j.i W) ∧ turns M E ∧ turns N (j.i E) ∧
    (∀ r, real M r → ∃ (side : Bool) (U s : M.obj), strategy M U ∧ wins M E q r U side ∧
      real M s ∧ (onBit M s (zero j.inside) ↔ side = true) ∧ describes j.inside W s U ∧
      strategy N (j.i U) ∧ describes j.outside (j.i W) (j.i s) (j.i U) ∧
      wins N (j.i E) (j.i q) (j.i r) (j.i U) side ∧
      ∃ g, real M g ∧ certificate j (wins M E q r U side) g) ∧
    maximalReading j Q V S W E q a b T f ∧
    (coinNull M (event M b) → cone M (fun x => I M p x x)) ∧
    (∀ d, condition M d → aeLe M (event M d) (event M b) →
      ∀ R g, namesReal M Q R g → forcedPlay j.inside Q V S W E q d g)

theorem probability_board (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cq : code M q) (c : absoluteness M p q) (g : ∀ x, real M x → ideal M p x)
    (v : ∀ r, real N r → cone N (fun x => I N (j.i p) x r)) :
    probabilityBoard j p q := by
  have o := fun r rr => inner_positive j z cq c (r:=r) rr (v _ ((j.real_iff _).mpr rr))
  obtain ⟨C,Q,V,cl⟩ := class_graph j.inside
  obtain ⟨S,rn⟩ := random_name j.inside z wo cl
  obtain ⟨W,w⟩ := Approx.dictionary j.inside
  obtain ⟨E,t⟩ := evens j.inside
  obtain ⟨a,b,T,f,m⟩ := ranked_maximum j z wo cl rn cq w t
  have y := m.1.2.2.2.2.2
  refine ⟨cq,c,across_ranks j cq c,g,o,C,Q,V,S,W,E,a,b,T,f,cl,
    fun _ => complete_probability j.inside z wo cl,calculus j.inside z wo cl rn,
    candidate_names j z wo cl rn cq,w,upward j w,t,turns_up j t,
    fun _ rr => pointwise_outward j z cq rr t w,m,?_,fun d s e R f' u =>
      (y.2 d ⟨s,e⟩ R f' u).2⟩
  intro l
  refine large_domain j.inside z cq c g ?_ w t m.1.1 (null_sub l fun _ rx => (y.1 _ rx).mpr)
  intro r rr
  obtain ⟨i,ri,k⟩ := o r rr
  exact ⟨_,ri,fun _ rx e => (k _ rx e).1⟩
end Brief824.Degree
