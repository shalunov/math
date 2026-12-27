import Combine824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {L R B : Lists M} {a : O M} {V x y : M.obj}

theorem section_solves (b : branch h L R a B) (s : solves (combine h L R) x y V) :
    ∃ U, solves B x y U ∧ ∀ i, Holds M U i ↔ Holds M V (pair h a i) := by
  obtain ⟨U,m,q⟩ := sectionIn h a V
  refine ⟨U,⟨m,?_⟩,q⟩
  intro i
  refine (q _).trans ((s.2 _).trans ?_)
  rw [clause,clause]
  refine or_congr (exists_congr fun k => and_congr (component h b i k).1 Iff.rfl)
    (or_congr (exists_congr fun k => and_congr (component h b i k).2.1 Iff.rfl)
      (or_congr ?_ ?_))
  · constructor
    · rintro ⟨j,e,t⟩
      obtain ⟨k,rfl,u⟩ := (component h b i j).2.2.1.mp e
      exact ⟨k,u,(q _).mpr t⟩
    · rintro ⟨k,u,t⟩
      exact ⟨_,(component h b i _).2.2.1.mpr ⟨k,rfl,u⟩,(q _).mp t⟩
  · constructor
    · rintro ⟨j,e,t⟩
      obtain ⟨k,rfl,u⟩ := (component h b i j).2.2.2.mp e
      exact ⟨k,u,(not_congr (q _)).mpr t⟩
    · rintro ⟨k,u,t⟩
      exact ⟨_,(component h b i _).2.2.2.mpr ⟨k,rfl,u⟩,(not_congr (q _)).mp t⟩

def link (M : Sets.{u}) (p q : M.obj) (A : Wire M) :=
  RelIn M A ∧ functional A ∧ ∀ x y, real M x → real M y → ∀ i k, A i k →
    (eval M p x y i.val ↔ eval M q x y k.val)
def route (M : Sets.{u}) (p q : M.obj) := ∃ A, link M p q A

theorem indent {p q : M.obj} (b : branch h L R a B) (vb : valid B) (s : stored B)
    (c : ∀ x y, real M x → real M y → ∀ i : O M, accepts B x y i ↔ eval M p x y i.val)
    (e : ∀ x y, real M x → real M y →
      ∃ V, solves (combine h L R) x y V ∧ ∀ i : O M, Holds M V i ↔ eval M q x y i.val) :
    route M p q := by
  refine ⟨_,Indexed.flip h (tag h a (Indexed.flip h s.2.2.2.2)),?_,?_⟩
  · intro i
    obtain ⟨k,t,v⟩ := vb.2 i
    refine ⟨_,⟨k,rfl,t⟩,?_⟩
    rintro _ ⟨j,rfl,g⟩
    rw [v _ g]
  · rintro x y rx ry i _ ⟨k,rfl,g⟩
    obtain ⟨V,t,d⟩ := e x y rx ry
    obtain ⟨U,m,v⟩ := section_solves h b t
    rw [← c _ _ rx ry,← d,← v]
    constructor
    · rintro ⟨T,u,l,o,z⟩
      obtain ⟨j,_,f⟩ := vb.2 i
      rw [UnionCode.unique h vb u m,(f l o).trans (f _ g).symm] at z
      exact z
    · exact fun z => ⟨_,m,_,g,z⟩

include h
theorem combine_codes {p q : M.obj} (cp : code M p) (cq : code M q) :
    ∃ r, code M r ∧ route M p r ∧ route M q r := by
  obtain ⟨l,m,a⟩ := to_plain h cp
  obtain ⟨k,n,b⟩ := to_plain h cq
  have u := stored_decode h m.1.1
  have v := stored_decode h n.1.1
  obtain ⟨r,cr,w⟩ := compile h (stored2 h u v) (valid2 h m.1.2 n.1.2)
  let C := combine h (decode h l) (decode h k)
  have e : ∀ x y, real M x → real M y →
      ∃ V, solves C x y V ∧ ∀ i : O M, Holds M V i ↔ eval M r x y i.val := by
    intro x y rx ry
    obtain ⟨⟨V,s,t⟩,z⟩ := w _ _ rx ry
    refine ⟨V,s,?_⟩
    intro i
    rw [← z]
    constructor
    · exact fun g => ⟨V,s,i,rfl,g⟩
    · rintro ⟨U,d,j,o,g⟩
      change i = j at o
      rw [t _ d,← o] at g
      exact g
  exact ⟨r,cr,indent h (.inl ⟨rfl,rfl⟩) m.1.2 u a e,indent h (.inr ⟨rfl,rfl⟩) n.1.2 v b e⟩

theorem follow_route {p q r : M.obj} (u : route M p q) (v : route M q r) : route M p r := by
  obtain ⟨A,l,d,w⟩ := u
  obtain ⟨B,k,t,z⟩ := v
  refine ⟨_,compose_in h l k,?_,?_⟩
  · intro i
    obtain ⟨j,f,g⟩ := d i
    obtain ⟨a,b,c⟩ := t j
    refine ⟨a,⟨j,f,b⟩,?_⟩
    rintro _ ⟨y,m,n⟩
    rw [g _ m] at n
    exact c _ n
  · rintro x y rx ry i j ⟨k,m,n⟩
    exact (w _ _ rx ry i k m).trans (z _ _ rx ry k j n)
end Brief824.Game
