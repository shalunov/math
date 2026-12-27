import CrossCandidate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {p b x y : M.obj} (g : Generic (first M) G) {Y : Set (Ext g).obj}

theorem step_simple (M : ZFCModel.{0}) (p a q b : M.obj) :
    StepBelow M M.omega (C M) (M.ordered p a) (M.ordered q b) ↔
    M.sub q p ∧ Edge M M.omega (C M) p (M.ordered a b) := by
  constructor
  · rintro ⟨i,j,u,v,_,h,k,d,rfl,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact ⟨d,t⟩
  exact fun ⟨d,t⟩ => ⟨_,_,_,_,_,rfl,rfl,d,rfl,t⟩

theorem triple_simple : Triple A (M.ordered p a) ↔ Valid M p ∧ M.mem a A.Q ∧ Covers M p a := by
  constructor
  · rintro ⟨r,c,h,k,d,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
    exact ⟨h,k,d⟩
  exact fun ⟨h,k,d⟩ => ⟨_,_,h,k,d,rfl⟩

theorem triple_up (e : Inclusion M V) (B : Stock V) (h : Triple A x) :
    Triple B (e.j x) := by
  obtain ⟨p,s,J,u,v,c,rfl⟩ := split_triple A h
  rw [e.ordered,e.ordered]
  refine (triple_iff _ _ _ _).mpr ⟨FirstTrace.lift_valid e u,pair_up e B v,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hz
  obtain ⟨d,t⟩ := c _ hy
  exact ⟨_,(e.graph _ _ _).mpr t⟩

def joint (A : Stock M) (g : Generic (first M) G) (Y : Set (Ext g).obj) : Set M.obj :=
  { z | Triple A z ∧ ∃ p a, z = M.ordered p a ∧ p ∈ G ∧ (emb g).j a ∈ Y }

theorem joint_iff (h : Triple A (M.ordered p a)) :
    M.ordered p a ∈ joint A g Y ↔ p ∈ G ∧ (emb g).j a ∈ Y := by
  constructor
  · rintro ⟨_,r,c,t,h,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
    exact ⟨h,k⟩
  exact fun b => ⟨h,_,_,rfl,b⟩

theorem joint_up (k : Generic (successor A g) Y) (h : x ∈ joint A g Y)
    (f : IU11121.Forcing.Refines (tripleOrder A) x y) : y ∈ joint A g Y := by
  obtain ⟨b,p,u,rfl,hp,w⟩ := h
  obtain ⟨r,v,hr,hv,c,rfl⟩ := f.2.1
  obtain ⟨s,d⟩ := (step_simple _ _ _ _ _).mp f.2.2
  refine ⟨⟨_,_,hr,hv,c,rfl⟩,_,_,rfl,g.weaker _ hp _ ⟨g.valid _ hp,hr,s⟩,k.weaker _ w _ ?_⟩
  exact ⟨k.valid _ w,((emb g).mem _ _).mpr hv,
    (compare_at A g (triple_simple.mp b).2.1 hv).mpr ⟨_,hp,d⟩⟩

end IU13B2.Dyadic.Cross
