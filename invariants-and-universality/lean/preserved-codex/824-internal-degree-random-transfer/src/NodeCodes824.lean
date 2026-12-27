import DecideBits824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {p q f g : M.obj}
include h

theorem full_code (cp : code M p) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y →
      ∃ U, Circuit.correct M p x y U ∧ ∀ i, nat M i → (eval M q x y i ↔ M.mem i U) := by
  obtain ⟨E,w,t⟩ := readCode h cp
  obtain ⟨a,v⟩ := expanded h w
  let L : Lists M := {expand h E with out := fun i j => j = pair h (three h) i}
  have r : RelIn M L.out := by
    obtain ⟨F,b⟩ := Indexed.flip h (tag h (three h) (diag h))
    refine ⟨F,fun i j => (b _ _).trans ?_⟩
    simp only [L,exists_eq_right]
  have s : stored L := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,r⟩
  have g' : valid L := ⟨v.1,fun _ => ⟨_,rfl,fun _ b => b⟩⟩
  obtain ⟨q,cq,b⟩ := compile h s g'
  refine ⟨q,cq,?_⟩
  intro x y rx ry
  obtain ⟨⟨V,m,u⟩,e⟩ := b x y rx ry
  obtain ⟨U,c,l⟩ := recovered h (E := E) m t
  refine ⟨U,c,?_⟩
  intro i ni
  refine (e ⟨i,ni⟩).symm.trans (Iff.trans ?_ (l ⟨i,ni⟩).symm)
  constructor
  · rintro ⟨B,o,k,z,y'⟩
    rw [u _ o,z] at y'
    exact y'
  · exact fun z => ⟨V,m,_,rfl,z⟩

theorem pullback (cp : code M p) (mf : codedMap M f) (mg : codedMap M g) :
    ∃ q, code M q ∧ ∀ x, real M x → ∀ i, nat M i →
      (eval M q x x i ↔ eval M p (M.app f x) (M.app g x) i) := by
  obtain ⟨a,u,b⟩ := mf.2
  obtain ⟨d,v,e⟩ := mg.2
  obtain ⟨r,z,cr,er⟩ := realize_matrix h (repeated h (given h u))
  obtain ⟨t,y,ct,et⟩ := realize_matrix h (repeated h (given h v))
  obtain ⟨q,c,l⟩ := export_code h (substitute h z y cr ct (given h cp))
  refine ⟨q,c,?_⟩
  intro x rx i ni
  let a' : Context M := ⟨M,same h,x,x,rx,rx⟩
  let k : O M := ⟨i,ni⟩
  have s : r a' k = M.app f x := by
    apply h.bit_ext (z a' k) (Word.image mf.1 rx)
    intro j nj
    exact (er a' k ⟨j,nj⟩).symm.trans ((mat_ok h (fun c _ => atCode a c) a' k ⟨j,nj⟩).trans
      (b _ _ rx nj).symm)
  have w : t a' k = M.app g x := by
    apply h.bit_ext (y a' k) (Word.image mg.1 rx)
    intro j nj
    exact (et a' k ⟨j,nj⟩).symm.trans ((mat_ok h (fun c _ => atCode d c) a' k ⟨j,nj⟩).trans
      (e _ _ rx nj).symm)
  have o := l a' k
  change eval M q x x i ↔ eval M p (r a' k) (t a' k) i at o
  rw [s,w] at o
  exact o

def nodeEvents (M : Sets.{u}) (p f g A : M.obj) :=
  events M A ∧ ∀ x, real M x → ∃ U, Circuit.correct M p (M.app f x) (M.app g x) U ∧
    ∀ i, nat M i → (event M (M.app A i) x ↔ M.mem i U)

theorem node_events (d : ∀ D, ∃ E, wellOrder M D E)
    (cp : code M p) (mf : codedMap M f) (mg : codedMap M g) :
    ∃ A, nodeEvents M p f g A := by
  obtain ⟨q,c,e⟩ := full_code h cp
  obtain ⟨r,b,t⟩ := pullback h c mf mg
  obtain ⟨A,a,u⟩ := separate_outputs h d b
  refine ⟨A,a,?_⟩
  intro x rx
  obtain ⟨U,w,l⟩ := e _ _ (Word.image mf.1 rx) (Word.image mg.1 rx)
  exact ⟨U,w,fun i ni => (u _ ni _ rx).trans ((t _ rx i ni).trans (l _ ni))⟩
end Brief824.Degree
