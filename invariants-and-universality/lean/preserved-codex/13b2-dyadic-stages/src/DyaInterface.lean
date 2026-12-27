import DyaTables
/-! Extensional interface to the separate continuous-map compiler. A graph at
coordinate i is internal and has a uniform finite input width. The conversion
from topological continuity is deliberately separate. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {s t i k j f u v : V.obj}

def GraphOf (V : ZFCModel.{0}) (s i f : V.obj) :=
  V.Map f (C V) (V.power i) ∧ ∀ x, V.mem x (C V) → ∀ y,
    V.atPair f x y ↔ Out V V.omega (C V) s i x y

def ClopenGraph (V : ZFCModel.{0}) (i f : V.obj) :=
  V.Map f (C V) (V.power i) ∧ ∃ k, V.mem k V.omega ∧ Fits V (C V) f i k

theorem term_graph (hk : V.mem k V.omega) (h : Term V V.omega (C V) s i k) :
    ∃ f, GraphOf V s i f ∧ ClopenGraph V i f := by
  obtain ⟨R,r⟩ := V.relate (C V) (V.power i)
    (push V.omega (push (C V) (push s (V.env i))))
    (fun a => Out V (a 2) (a 3) (a 4) (a 5) (a 0) (a 1)) (by apply dOut)
  change V.Rel (C V) (V.power i) R (Out V V.omega (C V) s i) at r
  obtain ⟨f,m,w⟩ := select r (fun x _ => by
    obtain ⟨v,p,b,_⟩ := term_total h hk x
    exact ⟨v,(V.laws.power_spec _ _).mpr b,p⟩)
  refine ⟨f,⟨m,?_⟩,m,k,hk,?_⟩
  · intro x hx y
    constructor
    · intro p
      rw [← map_at m p]
      exact w _ hx
    · intro p
      obtain ⟨_,_,_,uniq⟩ := term_total h hk x
      rw [(uniq _ p).trans (uniq _ (w _ hx)).symm]
      exact (m.2 _ hx).2
  · intro x y a b hx hy p q e
    obtain ⟨_,_,_,uniq⟩ := term_total h hk y
    have eq := (uniq _ (term_local h (w _ hx) e)).trans (uniq _ (w _ hy)).symm
    rw [← map_at m p,← map_at m q,eq]
    exact fun _ _ => Iff.rfl

theorem graph_term (A : Stock V) (hi : V.mem i V.omega) (c : ClopenGraph V i f) :
    ∃ s k, V.mem s A.stems ∧ V.mem k V.omega ∧ Term V V.omega (C V) s i k ∧
      GraphOf V s i f ∧ ∀ j l a b, Row V s j l a b → j = i := by
  obtain ⟨m,l,hl,w⟩ := c
  obtain ⟨D,h⟩ := V.cut V.omega (push (C V) (push f (V.env i)))
    (fun s => Fits V (s 1) (s 2) (s 3) (s 0)) (by unfold Fits MatchesWord; int16410)
  change ∀ k, V.mem k D ↔ V.mem k V.omega ∧ Fits V (C V) f i k at h
  obtain ⟨k,hk,min⟩ := V.laws.foundation D (nonempty_set ((h _).mpr ⟨hl,w⟩))
  obtain ⟨z,d⟩ := (h _).mp hk
  obtain ⟨t,r,give⟩ := word_table d
  obtain ⟨s,sm,rows⟩ := layer A hi z r
  have term : Term V V.omega (C V) s i k := by
    refine layer_term hi z r give (fun j e v => min _ e ((h _).mpr ⟨V.omega_ord.1 _ z _ e,v⟩)) ?_
    intro l a b _ _ _
    rw [rows]
    exact ⟨And.right,fun e => ⟨rfl,e⟩⟩
  refine ⟨s,k,sm,z,term,⟨m,?_⟩,fun _ _ _ _ p => ((rows _ _ _ _).mp p).1⟩
  intro x hx y
  obtain ⟨a,ha,sub,e⟩ := restrict_real V x k z
  obtain ⟨b,q⟩ := r.2 a ((V.laws.power_spec _ _).mpr sub)
  obtain ⟨v,p⟩ := m.2 _ hx
  have eq := bits_eq ((V.laws.power_spec _ _).mp v) ((V.laws.power_spec _ _).mp b)
    (give _ sub _ _ hx p e)
  have o : Out V V.omega (C V) s i x (V.app f x) := by
    rw [eq]
    exact ⟨bits_in b hi,_,z,_,ha,(rows _ _ _ _).mpr ⟨rfl,rfl,q⟩,e⟩
  obtain ⟨_,_,_,uniq⟩ := term_total term z x
  exact ⟨fun t => map_at m t ▸ o,fun a => (uniq _ o).trans (uniq _ a).symm ▸ p⟩

theorem graph_minimum (h : Term V V.omega (C V) s i k)
    (hk : V.mem k V.omega) (g : GraphOf V s i f)
    (d : Fits V (C V) f i j) (e : V.mem j k) : False := by
  obtain ⟨a,b,x,y,ha,hx,m,p,q,ne⟩ := term_min h hk e
  have u := (g.2 _ ha b).mpr p
  have v := (g.2 _ hx y).mpr q
  exact ne (bits_eq ((V.laws.power_spec _ _).mp (pair_domain g.1 u).2)
    ((V.laws.power_spec _ _).mp (pair_domain g.1 v).2) (d _ _ _ _ ha hx u v m))

theorem term_fits (h : Term V V.omega (C V) s i k) (hk : V.mem k V.omega)
    (g : GraphOf V s i f) : Fits V (C V) f i k := by
  intro x y a b hx hy p q e
  obtain ⟨_,_,_,uniq⟩ := term_total h hk y
  have eq := (uniq _ (term_local h ((g.2 _ hx _).mp p) e)).trans (uniq _ ((g.2 _ hy _).mp q)).symm
  subst b
  exact fun _ _ => Iff.rfl

theorem term_extensional (hk : V.mem k V.omega) (hj : V.mem j V.omega)
    (a : Term V V.omega (C V) s i k) (b : Term V V.omega (C V) t i j)
    (p : GraphOf V s i f) (q : GraphOf V t i f) :
    k = j ∧ ∀ l u v, V.mem l V.omega → V.mem u (C V) → V.mem v (C V) →
      (Row V s i l u v ↔ Row V t i l u v) := by
  have eq : k = j := by
    rcases V.omega_ord.2.2 _ _ hk hj with e|e|e
    · exact e
    · exact (graph_minimum b hj q (term_fits a hk p) e).elim
    · exact (graph_minimum a hk p (term_fits b hj q) e).elim
  subst j
  refine ⟨rfl,?_⟩
  intro l u v hl hu hv
  have entry {s : V.obj} (a : Term V V.omega (C V) s i k) (p : GraphOf V s i f) :
      Row V s i l u v ↔ l = k ∧ V.sub u k ∧ V.atPair f u v := by
    constructor
    · intro r
      have m := a.1 _ hl _ hu _ hv r
      exact ⟨m.1,m.2.1,(p.2 _ hu _).mpr ⟨hv,_,hl,_,hu,r,fun _ _ => Iff.rfl⟩⟩
    · rintro ⟨rfl,d,e⟩
      obtain ⟨y,hy,r,_⟩ := a.2.1 _ hu d
      have w := (p.2 _ hu y).mpr ⟨hy,_,hl,_,hu,r,fun _ _ => Iff.rfl⟩
      have z := (map_at p.1 w).symm.trans (map_at p.1 e)
      subst y
      exact r
  exact (entry a p).trans (entry b q).symm

end IU13B2.Dyadic
