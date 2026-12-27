import MomentGraph1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W F E B H : M.obj}

def Prices (o : Curve s) (W B H : M.obj) :=
  ∀ w : Vec s W, ∀ a : MagnitudeCut s, M.atPair H w.raw a.obj ↔ Price o B w a

theorem price_graph (h : Bank s W F) (e : Scores s W E) (o : Curve s) (B : M.obj) :
    ∃ P, Prices o W B P := by
  obtain ⟨H,b⟩ := moment_graph h o
  obtain ⟨D,d,t⟩ := thin_code h B
  obtain ⟨P,p⟩ := M.relate F s.R (push D (push E (push H (push s.R (M.env s.f)))))
    (fun u => ∀ x a m l, M.mem x (u 2) → M.mem a (u 5) → M.mem m (u 5) →
      Ground.Mult M (u 3) x (u 0) a → M.atPair (u 4) x m →
      Ground.Mult M (u 6) (u 1) m l → M.sub l a) (by unfold Ground.Mult; sets16410)
  change M.Rel F s.R P (fun w c => ∀ x a m l, M.mem x D → M.mem a s.R → M.mem m s.R →
      Ground.Mult M E x w a → M.atPair H x m → Ground.Mult M s.f c m l → M.sub l a) at p
  refine ⟨P,?_⟩
  intro w c
  rw [p.2 _ _ (h.contains w) c.valid]
  constructor
  · intro q x tx
    exact q _ _ _ _ ((t _).mpr tx) (score x w).valid (moment o x).valid
      ((e x w _ (score x w).valid).mpr rfl) ((b x _ (moment o x).valid).mpr rfl)
      ((val_plus c (moment o x)).mpr rfl)
  intro q x a m l hx ha hm j k u
  obtain ⟨x,rfl⟩ := (h _).mp (d _ hx)
  obtain rfl := (e x w _ ha).mp j
  obtain rfl := (b x _ hm).mp k
  obtain rfl := (val_plus c (moment o x)).mp u
  exact q x ((t _).mp hx)

def Bounds (o : Curve s) (W B H : M.obj) :=
  ∀ x : Vec s W, ∀ a : MagnitudeCut s, M.atPair H x.raw a.obj ↔ Bound o B x a

theorem bounds_graph (h : Bank s W F) (e : Scores s W E) (b : Prices o W B H) :
    ∃ P, Bounds o W B P := by
  obtain ⟨P,p⟩ := M.relate F s.R (push F (push E (push H (push s.R (M.env s.f)))))
    (fun u => ∀ w a m l, M.mem w (u 2) → M.mem a (u 5) → M.mem m (u 5) →
      Ground.Mult M (u 3) (u 0) w a → M.atPair (u 4) w m →
      Ground.Mult M (u 6) m (u 1) l → M.sub l a) (by unfold Ground.Mult; sets16410)
  change M.Rel F s.R P (fun x c => ∀ w a m l, M.mem w F → M.mem a s.R → M.mem m s.R →
      Ground.Mult M E x w a → M.atPair H w m → Ground.Mult M s.f m c l → M.sub l a) at p
  refine ⟨P,?_⟩
  intro x c
  rw [p.2 _ _ (h.contains x) c.valid]
  constructor
  · intro q w m u
    exact q _ _ _ _ (h.contains w) (score x w).valid m.valid
      ((e x w _ (score x w).valid).mpr rfl) ((b w m).mpr u)
      ((val_plus m c).mpr rfl)
  intro q w a m l hw ha hm j k u
  obtain ⟨w,rfl⟩ := (h _).mp hw
  obtain rfl := (e x w _ ha).mp j
  obtain rfl := (val_plus ⟨m,hm⟩ c).mp u
  exact q w _ ((b w ⟨m,hm⟩).mp k)

end IU1796.Lower
