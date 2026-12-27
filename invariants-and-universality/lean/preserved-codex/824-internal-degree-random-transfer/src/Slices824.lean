import RunUnique824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {F : Family M}
theorem slice_real (a : coded F) (c : Context M) (i : O M) :
    ∃ z, real c.B z ∧ ∀ k, F c (pair h i k) ↔ onBit c.B z (num c k) := by
  obtain ⟨p,cp,e⟩ := export_code h a
  have pc := (c.j.code_iff _).mpr cp
  obtain ⟨V,t,_⟩ := Circuit.semantics c.j.outside pc c.rx c.ry
  obtain ⟨U,_,q⟩ := sectionIn c.j.outside (two c.j.outside) V
  obtain ⟨S,_,s⟩ := sectionIn c.j.outside (num c i) U
  obtain ⟨z,rz,g⟩ := c.j.outside.characteristic (.mem 0 1) (fun _=>S)
  refine ⟨z,rz,fun k => ?_⟩
  have m : onBit c.B z (num c k) ↔ Holds c.B S (num c k) :=
    g _ (num c k).property
  simp only [m,s,q,← emitted c.j.outside pc c.rx c.ry t]
  unfold num
  rw [Bad.address]
  exact (e c _).symm

def matrix (P : Context M → O M → O M → Prop) (c : Context M) (k : O M) :=
  ∃ i n, k = pair h i n ∧ P c i n
variable {P : Context M → O M → O M → Prop}
theorem mat_ok (P : Context M → O M → O M → Prop) (c : Context M) (i k : O M) :
    matrix h P c (pair h i k) ↔ P c i k := by
  constructor
  · rintro ⟨a,b,e,t⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
    exact t
  · exact fun t => ⟨i,k,rfl,t⟩

theorem repeated (a : coded F) : coded (matrix h (fun c _ => F c)) := by
  refine split_index h (some_of h a (Principal.snd_in h)) ?_
  intro c i k
  simp only [any,Principal.snd_eq,mat_ok,exists_eq_left]

theorem aggregate (a : coded (matrix h P)) : coded (fun c i => ∀ k, P c i k) := by
  refine recode (every h a (Indexed.flip h (Principal.fst_in h))) ?_
  intro c i
  constructor
  · exact fun t k => (mat_ok h ..).mp (t _ ⟨k,rfl⟩)
  · rintro t _ ⟨k,rfl⟩
    exact (mat_ok h ..).mpr (t k)

theorem unrepeat (a : coded (matrix h (fun c i _ => F c i))) : coded F :=
  recode (aggregate h a) fun _ _ => ⟨fun e => e (zero h),fun e _ => e⟩

theorem simultaneous {G : Family M} (a : coded F)
    (e : ∀ c i, (∀ k, F c (pair h i k)) ↔ G c i) : coded G := by
  refine recode (aggregate h (P := fun c i k => F c (pair h i k)) ?_) e
  exact split_index h a fun c i k => (mat_ok h (fun b j l => F b (pair h j l)) c i k).symm
end Brief824.Degree
