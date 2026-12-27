import IU611Theta

/-! Descent of ordinary determinacy and dependent choice for sets of
reals. All payoffs, full response functions, and sequences are sets of
the corresponding membership structures. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j}

theorem squareUp (h : Square N r a) : Square M (j.up r) (j.up a) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp ht
  obtain ⟨x,y,hx,hy,rfl⟩ := h u hu
  exact ⟨_,_,j.mem.mpr hx,j.mem.mpr hy,j.ordered⟩

theorem causalDown {first : Bool} (hb : Space N b) (hf : N.Map f b b)
    (hc : Causal M (j.up b) (j.up f) first) : Causal N b f first := by
  intro n hn x y hx hy eq
  have m := j.mem.mpr hn
  rw [j.omega] at m
  have h := hc _ m _ _ (j.mem.mpr hx) (j.mem.mpr hy)
  have e : (if first then j.up n else M.succ (j.up n)) = j.up (if first then n else N.succ n) := by
    cases first
    · exact j.succ.symm
    rfl
  rw [e] at h
  have k (i) (hi : M.mem i (j.up (if first then n else N.succ n))) :
      M.app (j.up x) i = M.app (j.up y) i := by
    obtain ⟨l,hl,rfl⟩ := (j.members _ _).mp hi
    have lo : N.mem l N.omega := (omegaTrans N) _ (by
      split
      · exact hn
      exact zn.infinity.1.2 _ hn) _ hl
    rw [j.evaluate (graph ((hb _).mp hx)) lo,j.evaluate (graph ((hb _).mp hy)) lo,eq _ hl]
  have t := h k
  rw [j.evaluate (graph hf) hx,j.evaluate (graph hf) hy,
    j.evaluate (graph ((hb _).mp (hf.2 _ hx).1)) hn,
    j.evaluate (graph ((hb _).mp (hf.2 _ hy).1)) hn] at t
  exact j.injective t

theorem Shared.ad (h : Shared j c) (ad : AD M) : AD N := by
  intro b hb a sq
  have q := (streamsSmall (fun x hx => (hb x).mp hx)).real h.cantor
  rcases ad _ (h.space hb) _ (squareUp sq) with ⟨F,hf,p,k⟩|⟨F,hf,p,k⟩
  · obtain ⟨f,m,rfl⟩ := h.function q q hf
    refine .inl ⟨_,m,causalDown hb m p,fun y hy => ?_⟩
    have e := k _ (j.mem.mpr hy)
    rw [j.evaluate (graph m) hy,j.edge] at e
    exact e
  obtain ⟨f,m,rfl⟩ := h.function q q hf
  refine .inr ⟨_,m,causalDown hb m p,fun y hy => ?_⟩
  have e := k _ (j.mem.mpr hy)
  rw [j.evaluate (graph m) hy,j.edge] at e
  exact e

theorem Shared.dc (h : Shared j c) (dc : DCR M) : DCR N := by
  intro a r sub sq tot x hx
  have p (y) (hy : M.mem y (j.up a)) : Baire M y := by
    obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp hy
    unfold Baire;rw [←j.omega];exact j.mapUp (sub _ hu)
  have k (y) (hy : M.mem y (j.up a)) :
      ∃ v, M.mem v (j.up a) ∧ M.atPair (j.up r) y v := by
    obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp hy
    obtain ⟨v,hv,e⟩ := tot _ hu
    exact ⟨_,j.mem.mpr hv,j.edge.mpr e⟩
  obtain ⟨F,hf,e,step⟩ := dc _ _ p (squareUp sq) k _ (j.mem.mpr hx)
  rw [←j.omega] at hf
  obtain ⟨f,m,rfl⟩ := h.function ((omegaSmall N).real h.cantor) ((streamsSmall sub).real h.cantor) hf
  rw [←j.empty,j.evaluate (graph m) zn.infinity.1.1] at e
  refine ⟨_,m,j.injective e,fun n hn => ?_⟩
  have l := step _ (show M.mem (j.up n) M.omega from j.omega ▸ j.mem.mpr hn)
  rw [←j.succ,j.evaluate (graph m) hn,j.evaluate (graph m) (zn.infinity.1.2 _ hn),j.edge] at l
  exact l

end IU611.L
