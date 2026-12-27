import IU332Code
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def Host (M : Model.{u}) (Y h : M.obj) :=
  On M Y h ∧ Injects M Y h ∧ ∀ y, M.mem y Y → HC M (read M h y)

def Comp (M : Model.{u}) (s t : M.obj) := s ≠ t ∧ (M.sub s t ∨ M.sub t s)
def Induced (M : Model.{u}) (Y h g a : M.obj) :=
  Emb M (XS M) Y a ∧ (∀ s, X M s → ∃ t, X M t ∧ read M a s = read M g t) ∧
  ∀ s t, X M s → X M t → (Edge M h (read M a s) (read M a t) ↔ Comp M s t)

variable {Y h g a : M.obj}
theorem every_copy (ad : AD M) (host : Host M Y h) (p : Emb M (XS M) Y g) :
    ∃ a, Induced M Y h g a := by
  obtain ⟨f,_,hf⟩ := map_exists (XS M) (f:=fun s => read M h (read M g s)) (by fo)
  have r : Roots M f := by
    constructor
    · intro i j hi hj eq
      rw [hf _ hi,hf _ hj] at eq
      exact p.2.1 _ _ hi hj (host.2.1 _ _ (p.2.2 _ hi) (p.2.2 _ hj) eq)
    · intro s hs
      rw [hf _ ((memXS _ _).mpr hs)]
      exact host.2.2 _ (p.2.2 _ ((memXS _ _).mpr hs))
  obtain ⟨e,l,i,c,sp⟩ := uniform ad r
  obtain ⟨H,emb,cmp⟩ := actual_list r c sp
  obtain ⟨b,_,d,_,ref⟩ := free_copy ad emb
  let t (s : M.obj) := read M e (read M b s)
  have bu (s) (hs : X M s) : X M (read M b s) := d.2.2.1 _ hs.1
  have ts (s) (hs : X M s) : X M (t s) := c.2.2.1 _ (bu _ hs).1
  have bi (s u) (hs : X M s) (hu : X M u) (eq : read M b s = read M b u) : s = u :=
    d.2.1 _ _ ((mem_setsH _ _).mpr hs.1) ((mem_setsH _ _).mpr hu.1) eq
  obtain ⟨a,oa,ha⟩ := map_exists (XS M) (f:=fun s => read M g (t s)) (by unfold t; fo)
  have j (s) (hs : X M s) := (memXS _ _).mpr (ts _ hs)
  have inj : Injects M (XS M) a := by
    intro s u x y eq
    rw [ha _ x,ha _ y] at eq
    have hs := (memXS _ _).mp x
    have hu := (memXS _ _).mp y
    apply bi s u hs hu
    exact c.2.1 _ _ ((mem_setsH _ _).mpr (bu s hs).1) ((mem_setsH _ _).mpr (bu u hu).1)
      (p.2.1 _ _ (j s hs) (j u hu) eq)
  have readback (s) (hs : X M s) : read M h (read M a s) = root M f e (read M b s) := by
    rw [ha _ ((memXS _ _).mpr hs)]
    exact (hf _ (j s hs)).symm
  have le (s u) (hs : X M s) (hu : X M u) :
      Incl M (root M f e (read M b s)) (root M f e (read M b u)) i ↔ M.sub s u :=
    (cmp _ _ (bu _ hs) (bu _ hu)).symm.trans (ref _ _ hs.1 hu.1)
  refine ⟨a,⟨oa,inj,fun s x => ?_⟩,fun s hs => ⟨_,ts _ hs,ha _ ((memXS _ _).mpr hs)⟩,?_⟩
  · rw [ha _ x]
    exact p.2.2 _ (j _ ((memXS _ _).mp x))
  intro s u hs hu
  by_cases eq : s = u
  · subst u; exact iff_of_false (fun k => k.1 rfl) (fun k => k.1 rfl)
  have ne : read M a s ≠ read M a u := fun e' => eq (inj _ _
    ((memXS _ _).mpr hs) ((memXS _ _).mpr hu) e')
  have dif : read M b s ≠ read M b u := fun k => eq (bi _ _ hs hu k)
  have firstEq := first_unique (atHeight r c (bu s hs).1 (bu u hu).1 dif)
    (sp _ _ (bu s hs).1 (bu u hu).1 dif)
  unfold height at firstEq
  unfold Edge Comp
  dsimp only
  rw [readback s hs,readback u hu,firstEq,le s u hs hu,le u s hu hs]
  exact and_congr (iff_of_true ne eq) Iff.rfl

end IU332AD
