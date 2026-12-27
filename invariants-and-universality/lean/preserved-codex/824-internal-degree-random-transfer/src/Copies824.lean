import CodeOps824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Principal
def copies (R : Wire M) : Wire M := fun i k =>
  ∃ a b d, i = pair h a b ∧ k = pair h a d ∧ R b d

theorem copies_in {R : Wire M} (r : RelIn M R) : RelIn M (copies h R) := by
  obtain ⟨E,e⟩ := both_rel h (compose_in h (fst_in h) (Indexed.flip h (fst_in h)))
    (compose_in h (snd_in h) (compose_in h r (Indexed.flip h (snd_in h))))
  refine ⟨E,?_⟩
  intro i k
  obtain ⟨a,b,rfl⟩ := decompose h i
  obtain ⟨d,l,rfl⟩ := decompose h k
  rw [e]
  simp only [compose,fst_eq,snd_eq,copies,pair_eq]
  grind

theorem any_copy (R : Wire M) (v : O M → Prop) (a i : O M) :
    any (copies h R) v (pair h a i) ↔ any R (fun k => v (pair h a k)) i := by
  constructor
  · rintro ⟨_,⟨m,n,l,t,rfl,p⟩,u⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp t
    exact ⟨_,p,u⟩
  · exact fun ⟨k,t,r⟩ => ⟨_,⟨a,i,k,rfl,rfl,t⟩,r⟩

theorem copy_wf {R : Wire M} (w : WF M R) : WF M (copies h R) := by
  intro S sub ne
  obtain ⟨x,m⟩ := h.inhabited_of_ne ne
  obtain ⟨a,i,u⟩ := decompose h ⟨x,sub x m⟩
  have g : Holds M S (pair h a i) := u ▸ (show Holds M S ⟨x,sub x m⟩ from m)
  obtain ⟨T,t,q⟩ := sectionIn h a S
  obtain ⟨k,v,n⟩ := w T t (h.ne_empty ((q i).mpr g))
  refine ⟨_,(q k).mp v,?_⟩
  rintro _ z ⟨b,l,d,e,rfl,p⟩
  obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
  exact n _ ((q _).mpr z) p

theorem copy_func {R : Wire M} (v : functional R) : functional (copies h R) := by
  intro x
  obtain ⟨a,i,rfl⟩ := decompose h x
  obtain ⟨k,t,n⟩ := v i
  refine ⟨_,⟨a,i,k,rfl,rfl,t⟩,?_⟩
  rintro _ ⟨b,l,d,e,rfl,p⟩
  obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
  rw [n _ p]

def feed (R : Wire M) (a : O M) (T : Wire M) :=
  compose M (copies h R) (compose M (fun i k => k = pair h a i) T)

def plug (A L : Lists M) : Lists M where
  X := taggedRow h (zero h) A.X
  Y := taggedRow h (zero h) A.Y
  pos := fun i k => liftEdge h (zero h) (zero h) A.pos i k ∨
    liftEdge h (one h) (one h) (copies h L.pos) i k ∨
    liftEdge h (one h) (zero h) (feed h L.X (zero h) A.out) i k ∨
    liftEdge h (one h) (zero h) (feed h L.Y (one h) A.out) i k
  neg := Game.edges2 h A.neg (copies h L.neg)
  out := compose M (copies h L.out) (fun i k => k = pair h (one h) i)

theorem feed_in {R T : Wire M} (d : RelIn M R) (a : O M) (t : RelIn M T) :
    RelIn M (feed h R a T) :=
  compose_in h (copies_in h d) (compose_in h (in_graph h a) t)

theorem plug_stored {A L : Lists M} (d : stored A) (e : stored L) :
    stored (plug h A L) :=
  ⟨tag h _ d.1,tag h _ d.2.1,Indexed.union h (tagged h _ _ d.2.2.1)
    (Indexed.union h (tagged h _ _ (copies_in h e.2.2.1))
      (Indexed.union h (tagged h _ _ (feed_in h e.1 _ d.2.2.2.2))
        (tagged h _ _ (feed_in h e.2.1 _ d.2.2.2.2)))),
    Indexed.union h (tagged h _ _ d.2.2.2.1) (tagged h _ _ (copies_in h e.2.2.2.1)),
    compose_in h (copies_in h e.2.2.2.2) (in_graph h _)⟩
end Brief824.Degree
