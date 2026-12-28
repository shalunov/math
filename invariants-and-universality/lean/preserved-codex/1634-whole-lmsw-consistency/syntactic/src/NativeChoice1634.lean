import NativeInfinity1634
import CohenWeakOrdinals16410
import CohenSubordinalCollapse16410

/-! Ordinal labels and internal Choice. Each class has a set of possible
indices in a checked ground ordinal. The quotient picks its least index
and uses the public collapse of a suborder of an ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
namespace IU1634.Native
open IU16410 (Sets ZFCModel push ordered_inj)
open IU16410.CohenRealization IU11121.Forcing
namespace Labels
open IU16410.CohenRealization.Weak
variable {E : Sets.{0}} {A T k : E.obj}

def first (E : Sets.{0}) (T k x i : E.obj) :=
  E.mem i k ∧ E.atPair T x i ∧ ∀ j, E.mem j i → ¬E.atPair T x j

theorem firstD (l : Weak.Fragment E) (t k x i : Nat) :
    Weak.D E (fun s => first E (s t) (s k) (s x) (s i)) :=
  (Weak.D.atom E i k).both ((Weak.D.atPair l.toValOperations t x i).both
    (Weak.D.every (R:=fun s j => E.mem j (s i) → ¬E.atPair (s t) (s x) j)
      ((Weak.D.atom E 0 (i+1)).imp (Weak.D.atPair l.toValOperations (t+1) (x+1) 0).neg)))

theorem first_unique (ord : E.Ordinal k) {i j x} (h : first E T k x i) (r : first E T k x j) :
    i = j := by
  rcases ord.2.2 i j h.1 r.1 with e|u|v
  · exact e
  · exact (r.2.2 i u h.2.1).elim
  · exact (h.2.2 j v r.2.1).elim

theorem first_exists (l : Weak.Fragment E) (ord : E.Ordinal k) {x}
    (hit : ∃ i, E.mem i k ∧ E.atPair T x i) : ∃ i, first E T k x i := by
  obtain ⟨S,s⟩ := Weak.cut l k (push T (Weak.env x))
    (fun e => E.atPair (e 1) (e 2) (e 0)) (Weak.D.atPair l.toValOperations 1 2 0)
  obtain ⟨i,hi,r⟩ := hit
  obtain ⟨j,hj,m⟩ := l.foundation S
    (fun e => l.empty_spec i (e ▸ (s i).mpr ⟨hi,r⟩))
  obtain ⟨jk,t⟩ := (s j).mp hj
  exact ⟨j,jk,t,fun a ha p => m _ ha ((s a).mpr ⟨ord.1 _ jk _ ha,p⟩)⟩

def number (E : Sets.{0}) : Weak.Relation E :=
  fun s x y => ∃ i, first E (s 0) (s 1) x i ∧ E.atPair (s 2) i y

theorem numberD (l : Weak.Fragment E) : Weak.Coded E (number E) := by
  intro f x y
  apply Weak.D.some
  exact (firstD l (f 0+1) (f 1+1) (x+1) 0).both (Weak.D.atPair l.toValOperations (f 2+1) 0 (y+1))

theorem ord_labels (l : Weak.Fragment E) (ord : E.Ordinal k)
    (hit : ∀ x, E.mem x A → ∃ i, E.mem i k ∧ E.atPair T x i)
    (sep : ∀ x y i, E.atPair T x i → E.atPair T y i → x = y) :
    ∃ b, E.Ordinal b ∧ E.Equinum A b := by
  obtain ⟨R,r⟩ := Weak.cut l k (push A (push T (Weak.env k)))
    (fun e => ∃ x, E.mem x (e 1) ∧ first E (e 2) (e 3) x (e 0))
    (Weak.D.some ((Weak.D.atom E 0 2).both (firstD l 3 4 0 1)))
  have read (i) : E.mem i R ↔ E.mem i k ∧ ∃ x, E.mem x A ∧ first E T k x i := r i
  obtain ⟨b,bord,f,fm,inj,onto⟩ :=
    Weak.subordinal_equinum_ordinal l ord (A:=R) (fun i h => ((read i).mp h).1)
  let s := push T (push k (Weak.env f))
  have atR {x i} (hx : E.mem x A) (p : first E T k x i) : E.mem i R :=
    (read _).mpr ⟨p.1,x,hx,p⟩
  have total (x) (hx : E.mem x A) : ∃! y, number E s x y := by
    obtain ⟨i,p⟩ := first_exists l ord (hit x hx)
    refine ⟨E.app f i,⟨i,p,(fm.2 _ (atR hx p)).2⟩,?_⟩
    rintro y ⟨j,q,m⟩
    have eq : i=j := first_unique ord p q
    subst j
    exact (weak_map_fields l.toValOperations fm m).2.2.symm
  obtain ⟨g,gr,rel⟩ := Weak.functional_graph l A b (numberD l) s total
    (fun _ _ _ ⟨_,_,w⟩ => (weak_map_fields l.toValOperations fm w).2.1)
  have gm := gr.toMap l.toValOperations
  refine ⟨b,bord,g,gm,?_,?_⟩
  · intro x y hx hy e
    obtain ⟨i,p,u⟩ := (rel _ hx _).mp (gm.2 _ hx).2
    obtain ⟨j,q,v⟩ := (rel _ hy _).mp (gm.2 _ hy).2
    have eq := inj _ _ (atR hx p) (atR hy q)
      ((weak_map_fields l.toValOperations fm u).2.2.trans
        (e.trans (weak_map_fields l.toValOperations fm v).2.2.symm))
    subst j
    exact sep x y i p.2.1 q.2.1
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := onto _ hy
    obtain ⟨_,x,hx,p⟩ := (read _).mp hi
    exact ⟨x,hx,gr.app_eq l.toValOperations ((rel _ hx _).mpr ⟨i,p,(fm.2 _ hi).2⟩)⟩

end Labels
end IU1634.Native
