import EventGraph824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

theorem group_tags {R : O M → Wire M} (u : RelIn M (group h R)) (a b : O M) :
    RelIn M (group h (fun k => liftEdge h a b (R k))) := by
  have l (t : O M) : RelIn M (copies h (taggedRow h t Eq)) :=
    copies_in h (tag h t (diag h))
  obtain ⟨E,e⟩ := compose_in h (l a) (compose_in h u (Indexed.flip h (l b)))
  refine ⟨E,?_⟩
  intro i j
  obtain ⟨m,s,rfl⟩ := decompose h i
  obtain ⟨n,t,rfl⟩ := decompose h j
  obtain ⟨c,x,rfl⟩ := decompose h s
  obtain ⟨d,y,rfl⟩ := decompose h t
  rw [e,group_pair,lift_iff]
  constructor
  · rintro ⟨_,⟨k,v,u',e₁,rfl,f⟩,z,g,l',w,r,e₂,e₃,p⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e₁
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e₂
    subst z
    rw [taggedRow_iff] at f p
    obtain ⟨rfl,rfl⟩ := f
    obtain ⟨rfl,rfl⟩ := p
    obtain ⟨o,m'⟩ := (group_pair h ..).mp g
    exact ⟨o,rfl,rfl,m'⟩
  · rintro ⟨rfl,rfl,rfl,s⟩
    exact ⟨_,⟨_,_,x,rfl,rfl,x,rfl,rfl⟩,_,(group_pair h R m m x y).mpr ⟨rfl,s⟩,
      m,_,y,rfl,rfl,y,rfl,rfl⟩

noncomputable def root := pair h (three h) (pair h (two h) (zero h))
def bank (A : M.obj) : Lists M where
  X := compose M (Principal.snd h) (expand h M.empty).X
  Y := compose M (Principal.snd h) (expand h M.empty).Y
  pos := group h (fun k => liftEdge h (four h) (three h) (bitGraph A k))
  neg := copies h (expand h M.empty).neg
  out := fun a k => k = pair h a (root h)

variable {A : M.obj}
theorem bank_stored (es : events M A) : stored (bank h A) := by
  refine ⟨compose_in h (Principal.snd_in h) (doubleTag h _ _),
    compose_in h (Principal.snd_in h) (doubleTag h _ _),
    group_tags h (internal_graph h es) _ _,
    copies_in h (tagged h _ _ (gateIn h)),?_⟩
  refine rel_by h _ (Syntax.index 3 1 4 0) (push M.omega fun _ => (root h).val) ?_
  intro i k _
  rw [index_ok h _ _ _ _ _ rfl]
  exact ⟨fun t => Subtype.ext (Address.index_unique h t (Indexed.index h i (root h))),
    fun e => e.symm ▸ Indexed.index h i (root h)⟩

theorem bank_valid (es : events M A) : valid (bank h A) := by
  let R := fun a : O M => fun i k =>
    liftEdge h (four h) (three h) (bitGraph A a) i k ∨ (expand h M.empty).neg i k
  refine ⟨?_,fun _ => ⟨_,rfl,fun _ e => e⟩⟩
  have w (a : O M) : WF M (R a) := by
    have t : WF M (bitGraph A a) := by
      obtain ⟨E,v,r⟩ := readCode h (es.2 _ a.property)
      exact v.congr fun i k => (r i k).symm
    refine wf_layout h t ?_
    intro i j k l e
    simp only [R,expand,lift_iff] at e
    grind
  refine (group_wf h w).congr ?_
  intro i k
  obtain ⟨a,m,rfl⟩ := decompose h i
  obtain ⟨b,n,rfl⟩ := decompose h k
  change _ ↔ group h _ _ _ ∨ group h (fun _ => (expand h M.empty).neg) _ _
  simp only [group_pair,R]
  grind
end Brief824.Degree
