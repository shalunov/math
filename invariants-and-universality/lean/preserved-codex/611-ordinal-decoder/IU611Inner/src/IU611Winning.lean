import IU611Turns

/-! Pull back an actual winning strategy, with the same graph on all
legal histories. Transfer continuity using equality of the full spaces
of plays and agreement on every initial segment. -/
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

variable {j} {p n : N.obj}

theorem Shared.follows (h : Shared j c) (hd : RealImage N c d) (ha : Positions N d b a)
    (hf : N.Map f a d) (hx : N.Map x N.omega d) (k : Follows N d b f x) :
    Follows M (j.up d) (j.up b) (j.up f) (j.up x) := by
  intro m hm t v hv sub
  rw [←j.omega] at hm
  obtain ⟨n,hn,rfl⟩ := (j.members _ _).mp hm
  obtain ⟨s,hs,rfl⟩ := h.history hd hn hv
  have e := (h.turn hn).mp t
  have l := (ha _).mpr ⟨_,hn,e,hs⟩
  rw [j.evaluate (graph hx) hn,j.evaluate (graph hf) l,k _ hn e _ hs (j.sub.mp sub)]

theorem Shared.wins (h : Shared j c) (ad : AD N) (hd : RealImage N c d)
    {P : M.obj → Prop} {Q : N.obj → Prop}
    (eq : ∀ x, N.Map x N.omega d → (P (j.up x) ↔ Q x))
    (k : Wins M (j.up d) (j.up b) P) : Wins N d b Q := by
  obtain ⟨A,F,pa,m,w⟩ := k
  obtain ⟨a,ha,s,rfl⟩ := h.positions ad hd pa
  obtain ⟨f,hf,rfl⟩ := h.function s hd m
  refine ⟨_,_,ha,hf,fun x hx l => (eq _ hx).mp (w _ ?_ (h.follows hd ha hf hx l))⟩
  rw [←j.omega]
  exact j.mapUp hx

theorem Shared.determined (h : Shared j c) (ad : AD N) (hd : RealImage N c d)
    {P : M.obj → Prop} {Q : N.obj → Prop}
    (eq : ∀ x, N.Map x N.omega d → (P (j.up x) ↔ Q x))
    (k : Determined M (j.up d) P) : Determined N d Q := by
  rw [Determined,←j.empty,←oneUp j] at k
  exact k.imp (h.wins ad hd eq) (h.wins ad hd (fun x hx => not_congr (eq x hx)))

theorem Shared.plays (h : Shared j c) (hd : RealImage N c d)
    (hp : ∀ x, N.mem x p ↔ N.Map x N.omega d) :
    ∀ x, M.mem x (j.up p) ↔ M.Map x M.omega (j.up d) := by
  intro u
  rw [←j.omega,j.members]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact j.mapUp ((hp _).mp hx)
  intro hu
  obtain ⟨x,hx,rfl⟩ := h.function ((omegaSmall N).real h.cantor) hd hu
  exact ⟨_,(hp _).mpr hx,rfl⟩

theorem through (hx : N.Map x N.omega d) (hy : N.Map y N.omega d) (hn : N.mem n N.omega) :
    Through M (j.up d) (j.up n) (j.up x) (j.up y) ↔ Through N d n x y := by
  constructor
  · intro h i hi
    have m := (omegaTrans N) _ hn _ hi
    have e := (h _ (j.mem.mpr hi)).2
    rw [j.evaluate (graph hx) m,j.evaluate (graph hy) m] at e
    exact ⟨(hx.2 _ m).1,j.injective e⟩
  intro h u hu
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
  have m := (omegaTrans N) _ hn _ hi
  rw [j.evaluate (graph hx) m,j.evaluate (graph hy) m,(h _ hi).2]
  exact ⟨j.mem.mpr (hy.2 _ m).1,rfl⟩

theorem Shared.continuous (h : Shared j c) (hd : RealImage N c d)
    (hp : ∀ x, N.mem x p ↔ N.Map x N.omega d) (hf : GraphOn N f p)
    (out : ∀ x, N.mem x p → Baire N (N.app f x)) (k : ContinuousReadout N d f) :
    ContinuousReadout M (j.up d) (j.up f) := by
  intro u hu m hm
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp ((h.plays hd hp _).mpr hu)
  rw [←j.omega] at hm
  obtain ⟨n,hn,rfl⟩ := (j.members _ _).mp hm
  obtain ⟨l,hl,e⟩ := k x ((hp _).mp hx) n hn
  refine ⟨_,j.omega ▸ j.mem.mpr hl,fun v hv hv' => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp ((h.plays hd hp _).mpr hv)
  rw [j.evaluate hf hx,j.evaluate hf hy,←j.omega]
  exact (through (out _ hx) (out _ hy) hn).mpr
    (e y ((hp _).mp hy) ((through ((hp _).mp hx) ((hp _).mp hy) hl).mp hv'))

end IU611.L
