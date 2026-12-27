import AddInput824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Principal
open Indexed UnionCode Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def fst (i j : O M) := ∃ k, i = pair h j k
def snd (i j : O M) := ∃ k, i = pair h k j

theorem fst_in : RelIn M (fst h) := by
  refine rel_by h _ (someQ (Syntax.index 4 1 0 2)) (fun _ => M.omega) ?_
  intro x y t
  rw [some_ok]
  constructor
  · rintro ⟨k,a⟩
    rw [index_ok h _ _ _ _ _ rfl] at a
    exact ⟨⟨k,a.2.1⟩,Subtype.ext (Address.index_unique h a (Indexed.index h y ⟨k,a.2.1⟩))⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.val,(index_ok h _ _ _ _ _ rfl).mpr (Indexed.index h y k)⟩

theorem snd_in : RelIn M (snd h) := by
  refine rel_by h _ (someQ (Syntax.index 4 0 1 2)) (fun _ => M.omega) ?_
  intro x y t
  rw [some_ok]
  constructor
  · rintro ⟨k,a⟩
    rw [index_ok h _ _ _ _ _ rfl] at a
    exact ⟨⟨k,a.1⟩,Subtype.ext (Address.index_unique h a (Indexed.index h ⟨k,a.1⟩ y))⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.val,(index_ok h _ _ _ _ _ rfl).mpr (Indexed.index h k y)⟩

theorem fst_eq (a b j : O M) : fst h (pair h a b) j ↔ j = a := by
  simp only [fst,pair_eq]
  exact ⟨fun ⟨_,p,_⟩ => p.symm,fun u => ⟨b,u.symm,rfl⟩⟩
theorem snd_eq (a b j : O M) : snd h (pair h a b) j ↔ j = b := by
  simp only [snd,pair_eq]
  exact ⟨fun ⟨_,_,p⟩ => p.symm,fun u => ⟨a,rfl,u.symm⟩⟩

include h in
theorem both_rel {A B : Wire M} (p : RelIn M A) (q : RelIn M B) :
    RelIn M (fun i j => A i j ∧ B i j) := by
  obtain ⟨E,e⟩ := p
  obtain ⟨F,f⟩ := q
  refine rel_by h _ (both (cell 3 1 0) (cell 4 1 0)) (push E fun _ => F) ?_
  intro i j t
  rw [both_ok,cell_ok _ h,cell_ok _ h]
  exact and_congr (e i j) (f i j)

theorem couples {f : M.obj} (mf : Word.allBasic h f) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i w,
      (eval M q x y (pair h (zero h) (pair h i w)).val ↔
        Word.cylinder h (M.app f x) w ∧ ¬ onBit M y i) ∧
      (eval M q x y (pair h (one h) (pair h i w)).val ↔
        Word.cylinder h (M.app f x) w ∧ onBit M y i) := by
  obtain ⟨p,cp,R,r,funR,tests⟩ := add_input h mf
  have word := compose_in h (snd_in h) (compose_in h (snd_in h) r)
  have bit := compose_in h (fst_in h) (in_graph h (one h))
  obtain ⟨q,cq,e⟩ := conjunction h cp (Indexed.union h word (tag h (one h) bit))
    (tag h (zero h) bit)
  refine ⟨q,cq,?_⟩
  intro x y rx ry i w
  obtain ⟨t,u⟩ := tests x y rx ry
  obtain ⟨a,wa,un⟩ := funR w
  have ne := (numbers h).1
  have c : ∀ v j, compose M (snd h) (compose M (snd h) R)
      (pair h v (pair h i w)) j ↔ j = a := by
    intro v j
    simp only [compose,snd_eq,exists_eq_left]
    exact ⟨un j,fun z => z.symm ▸ wa⟩
  have b : ∀ v z j,
      (∃ k, pair h v (pair h i w) = pair h z k ∧
        compose M (fst h) (fun i j => j = pair h (one h) i) k j) ↔
        v = z ∧ j = pair h (one h) i := by
    intro v z j
    simp only [pair_eq,compose]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,a,t',rfl⟩
      rw [(fst_eq h ..).mp t']
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,⟨rfl,rfl⟩,i,(fst_eq h ..).mpr rfl,rfl⟩
  rw [e _ _ rx ry,e _ _ rx ry,← t w a wa,← u i]
  simp only [requiresAt,c,b]
  grind
end Brief824.Principal
